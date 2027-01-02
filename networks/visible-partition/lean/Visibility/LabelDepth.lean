module
public import Visibility.LabelStars

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor Function Real
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {n : ℕ} {d b t : ℝ}

def eventAt (t : ℝ) (A : Graph n → Prop) (x : Labels n L) :=
  prob (M.channel t x) A

theorem event_mean (t : ℝ) (A : Graph n → Prop) :
    (M.iid n).expect (M.eventAt t A) = prob (M.law n t) A := by
  rw [prob,Model.law,output_expect]
  rfl

theorem event_at_pos (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hv : 0 < t/(n:ℝ)) (hs : t/n*b ≤ 1/2) (A : Graph n → Prop) (ha : ∃ g, A g)
    (x : Labels n L) : 0 < M.eventAt t A x := by
  obtain ⟨g,hg⟩ := ha
  rw [eventAt,prob,M.law_product,expect]
  apply Finset.sum_pos' (fun i _ => mul_nonneg (nonneg _ _) (hit_mem _ _).1)
  exact ⟨g,Finset.mem_univ _,mul_pos (product_pos (M.inside hd hw hv hs x) _)
    (by simp [hit,hg])⟩

theorem edit_conditional (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hv : 0 < t/(n:ℝ)) (hs : t/n*b ≤ 1/2) (A : Graph n → Prop)
    (x : Labels n L) (a : L) (i : Fin n) (ha : 0 < prob (M.channel t x) A) :
    (eventLaw (M.channel t x) A ha).expect (M.editLR t x a i) =
    M.eventAt t A (update x i a) / M.eventAt t A x := by
  rw [NoiseFloor.event_mean]
  simp only [eventAt,prob,law_product,editLR]
  congr 1
  rw [density_expect (M.inside hd hw hv hs x) (M.inside hd hw hv hs (update x i a))]
  exact expect_congr _ fun _ => mul_comm _ _

theorem label_variance (hd : 0 < d) (hb : 1 ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (ht : 0 < t) (hv : 0 < t/(n:ℝ)) (hs : t/n*b ≤ 1/2)
    (A : Graph n → Prop) (ha : ∃ g, A g) :
    let f := fun x => depth (M.eventAt t A x)
    (M.iid n).covariance f f ≤ 2*(2*budget (2*exp (2*t*b^2/d))) := by
  have : Nonempty L := M.inhabited
  have hc : 1 ≤ 2*exp (2*t*b^2/d) := by
    linarith [one_le_exp_iff.mpr (show 0 ≤ 2*t*b^2/d by positivity)]
  have hp := M.event_at_pos hd hw hv hs A ha
  apply variance_iid _ M.prior
  intro x a
  let p := fun e => coin (M.probabilities t x e)
  have he : M.channel t x = pi p := M.law_product t x
  have hstar := M.edit_stars hd hb hw hv hs x a
  have h (i : Fin n) := M.edit_conditional hd hw hv hs A x a i (hp x)
  have h' : 0 < prob (pi p) A := by rw [← he]; exact hp x
  have hf (i : Fin n) : (eventLaw (pi p) A h').expect (M.editLR t x a i) =
      M.eventAt t A (update x i a)/prob (pi p) A := by
    rw [NoiseFloor.event_mean,← he]
    exact (NoiseFloor.event_mean (M.channel t x) A (hp x) (M.editLR t x a i)).symm.trans (h i)
  have hh := depth_gradient p hstar hc A h'
    (v := fun i => M.eventAt t A (update x i a))
    (fun i => ⟨hp _,prob_le _ _⟩) hf
  rw [← he] at hh
  exact hh

end SBM
end Visibility
