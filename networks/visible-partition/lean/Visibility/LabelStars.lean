module
public import Visibility.EdgeDensity
public import Visibility.PosteriorGradient
public import Visibility.OneSidedVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor Function Real
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {n : ℕ} {d b t : ℝ}

def probabilities (t : ℝ) (x : Labels n L) := fun e => t/n*M.weights n x e

theorem law_product (t : ℝ) (x : Labels n L) :
    M.channel t x = NoiseFloor.product (M.probabilities t x) := by
  rw [Model.channel_eq]; rfl

theorem inside (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hv : 0 < t/(n:ℝ)) (hs : t/n*b ≤ 1/2) (x : Labels n L) (e : Edge n) :
    M.probabilities t x e ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨mul_pos hv (hd.trans_le (hw _ _).1),
    (mul_le_mul_of_nonneg_left (hw _ _).2 hv.le).trans_lt (hs.trans_lt (by norm_num))⟩

def editLR (t : ℝ) (x : Labels n L) (a : L) (i : Fin n) :=
  likelihood (M.probabilities t x) (M.probabilities t (update x i a))

theorem local_edit (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hv : 0 < t/(n:ℝ)) (hs : t/n*b ≤ 1/2)
    (x : Labels n L) (a : L) (i : Fin n) : LocalStar i (M.editLR t x a i) := by
  intro g e u h₁ h₂
  unfold editLR likelihood
  apply Finset.prod_congr rfl
  intro l _
  by_cases he : l = e
  · subst l
    have hr := M.inside hd hw hv hs x e
    have hh : M.probabilities t (update x i a) e = M.probabilities t x e := by
      simp only [probabilities,Model.weights,update_of_ne h₁,update_of_ne h₂]
    rw [hh]
    simp only [coinRatio,div_self hr.1.ne',div_self (sub_pos.mpr hr.2).ne',ite_self]
  rw [update_of_ne he]

theorem edit_cost (hd : 0 < d) (hb : 1 ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hv : 0 < t/(n:ℝ)) (hs : t/n*b ≤ 1/2)
    (x : Labels n L) (i : Fin n) (a c : L) :
    let p := M.probabilities t (update x i a)
    let q := M.probabilities t (update x i c)
    (NoiseFloor.product p).expect (fun g => likelihood p q g ^ 2) ≤ exp (2*t*b^2/d) := by
  have hn : (n:ℝ) ≠ 0 := by intro h; simp [h] at hv
  have hu (y : Labels n L) (e : Edge n) : M.weights n y e ∈ Set.Icc d b := hw _ _
  have hb' := zero_lt_one.trans_le hb
  have h := abs_star M.toModel (n := n) (h := b)
    (fun y e => ⟨M.positive _ _,(hu y e).2⟩) hb' x i a c
  apply (sparse_second hv hd (hu _) (hu _) hs).trans
  apply exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(t/n)*b/d)).trans_eq
  field_simp

theorem edit_stars (hd : 0 < d) (hb : 1 ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hv : 0 < t/(n:ℝ)) (hs : t/n*b ≤ 1/2) (x : Labels n L) (a : L) :
    Stars (fun e => coin (M.probabilities t x e)) (M.editLR t x a) (2*exp (2*t*b^2/d)) := by
  have hp := M.inside hd hw hv hs
  refine ⟨fun i g => density_pos (hp x) (hp (update x i a)) g,fun i => ?_,
    M.local_edit hd hw hv hs x a,fun i => ?_⟩
  · simpa only [expect_const,mul_one,NoiseFloor.product,editLR] using
      (density_expect (hp x) (hp (update x i a)) (fun _ => 1)).symm
  · let p := M.probabilities t x
    let q := M.probabilities t (update x i a)
    change (NoiseFloor.product p).expect (fun g => likelihood p q g ^ 2) +
      (NoiseFloor.product p).expect (fun g => 1/likelihood p q g) ≤ _
    rw [inverse_moment (hp x) (hp (update x i a)),two_mul]
    have h₁ := M.edit_cost hd hb hw hv hs x i (x i) a
    have h₂ := M.edit_cost hd hb hw hv hs x i a (x i)
    simp only [update_eq_self] at h₁ h₂
    exact add_le_add h₁ h₂

end SBM
end Visibility
