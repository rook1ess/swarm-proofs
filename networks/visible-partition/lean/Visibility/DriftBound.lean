module
public import Visibility.DriftCell

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Drift
open Astra.Binary

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

variable {a b c d : ℝ} {w v h : X → I → ℝ} {u r : Y → I → ℝ}
    (m : FiniteLaw X) (l : FiniteLaw Y)

/-- Cost of the perturbing part, determined solely by the first experiment. -/
def cost (w h : X → I → ℝ) (c : ℝ) :=
  c * (obsLaw m w c).expect fun g =>
    ∑ i, ((post m w c g).expect fun x => h x i)^2

theorem cost_nonneg (w h : X → I → ℝ) (hc : 0 ≤ c) :
    0 ≤ cost m w h c :=
  mul_nonneg hc (expect_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cost_scale (w h : X → I → ℝ) (c k : ℝ) :
    cost m w (fun x i => k*h x i) c = k^2 * cost m w h c := by
  simp only [cost,expect_mul_left,mul_pow,← Finset.mul_sum]
  ring

theorem bound (hd : 0 < d) (hs : Small c b) (ha : 0 < a)
    (hw : ∀ x i, w x i ∈ Set.Icc d b) (hu : ∀ y i, u y i ∈ Set.Icc d b)
    (hh : ∀ x i, |h x i| ≤ b) (hv : ∀ x i, v x i = -a*w x i+h x i)
    (hr : ∀ y i, r y i = -a*u y i) :
    ∑ g, ∑ i, cell (mass m w c) (mass l u c) (flux m w v c) (flux l u r c) g i ≤
      factor a d b * (2*cost m w h c + 8*b^4*Fintype.card I*c^2) := by
  refine (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ =>
    cell_bound m l hd hs ha hw hu hh hv hr g i).trans_eq ?_
  let E := fun g i => ((post m w c g).expect fun x => h x i)^2
  change ∑ g, ∑ i, (obsLaw m w c).weight g * (c*factor a d b) *
    (2*E g i + 8*c*b^4) = _
  let P := obsLaw m w c
  calc
    _ = ∑ g, P.weight g * ((c*factor a d b) *
          (2*(∑ i, E g i) + Fintype.card I * (8*c*b^4))) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,mul_assoc]
    _ = _ := by
      change P.expect (fun g => (c*factor a d b) *
        (2*(∑ i, E g i) + Fintype.card I * (8*c*b^4))) = _
      rw [expect_mul_left,expect_add,expect_mul_left,expect_const]
      change _ = factor a d b * (2*(c * P.expect (fun g => ∑ i, E g i)) + _)
      ring

variable {w' : ℝ → X → I → ℝ} {u' : ℝ → Y → I → ℝ}

def slope (w' : ℝ → X → I → ℝ) (u' : ℝ → Y → I → ℝ)
    (v : ℝ → X → I → ℝ) (r : ℝ → Y → I → ℝ) (c s : ℝ) :=
  ∑ g, ∑ i, cell (mass m (w' s) c) (mass l (u' s) c)
    (flux m (w' s) (v s) c) (flux l (u' s) (r s) c) g i

/-- A finite comparison at an interior parameter. No reference posterior
appears on the right. Both laws may have latent variables. -/
theorem compare {a : ℝ → ℝ} {h v : ℝ → X → I → ℝ} {r : ℝ → Y → I → ℝ}
    (hd : 0 < d) (hs : Small c b)
    (ha : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < a s)
    (hw : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x i, w' s x i ∈ Set.Icc d b)
    (hu : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ y i, u' s y i ∈ Set.Icc d b)
    (hh : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x i, |h s x i| ≤ b)
    (hv : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x i, HasDerivAt (fun z => w' z x i) (v s x i) s)
    (hr : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ y i, HasDerivAt (fun z => u' z y i) (r s y i) s)
    (hV : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x i, v s x i = -a s*w' s x i+h s x i)
    (hR : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ y i, r s y i = -a s*u' s y i) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1,
      Pin.KL (obsLaw m (w' 1) c) (obsLaw l (u' 1) c) -
      Pin.KL (obsLaw m (w' 0) c) (obsLaw l (u' 0) c) ≤
      factor (a s) d b * (2*cost m (w' s) (h s) c + 8*b^4*Fintype.card I*c^2) := by
  let f := fun z => kl (mass m (w' z) c) (mass l (u' z) c)
  have H (z) (hz : z ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (slope m l w' u' v r c z) z :=
    kl_changes (mass_changes m (u := w') (hv z hz) (valid hd hs (hw z hz)))
      (mass_changes l (u := u') (hr z hz) (valid hd hs (hu z hz)))
      (mass_pos m (valid hd hs (hw z hz))) (mass_pos l (valid hd hs (hu z hz)))
  obtain ⟨s,hz,he⟩ := exists_hasDerivAt_eq_slope f (slope m l w' u' v r c) zero_lt_one
    (fun z hh => (H z hh).continuousAt.continuousWithinAt)
    (fun z hh => H z (Set.Ioo_subset_Icc_self hh))
  have h' := Set.Ioo_subset_Icc_self hz
  have heq (z) (h : z ∈ Set.Icc (0:ℝ) 1) :
      f z = Pin.KL (obsLaw m (w' z) c) (obsLaw l (u' z) c) :=
    kl_weights (mass_pos l (valid hd hs (hu z h)))
  rw [sub_zero,div_one,heq 1 ⟨zero_le_one,le_rfl⟩,heq 0 ⟨le_rfl,zero_le_one⟩] at he
  refine ⟨s,hz,?_⟩
  rw [← he]
  exact bound m l hd hs (ha s h') (hw s h') (hu s h') (hh s h') (hV s h') (hR s h')

end Drift
end Visibility
