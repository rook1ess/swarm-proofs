module
public import Visibility.LogJump

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
open Real
variable {n : ℕ} (p : Edge n → FiniteLaw Bool) {C : ℝ} {R : Fin n → Graph n → ℝ}

def depth (w : ℝ) := log (1 + -log w)

theorem depth_nonneg {w : ℝ} (h : w ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ depth w :=
  log_nonneg (le_add_of_nonneg_right (neg_nonneg.mpr (log_nonpos h.1.le h.2)))

theorem depth_anti {w v : ℝ} (hw : 0 < w) (hv : v ≤ 1) (h : w ≤ v) :
    depth v ≤ depth w :=
  log_le_log (add_pos_of_pos_of_nonneg one_pos (neg_nonneg.mpr
    (log_nonpos (hw.le.trans h) hv))) (add_le_add le_rfl (neg_le_neg (log_le_log hw h)))

theorem depth_gradient (h : Stars p R C) (hc : 1 ≤ C)
    (A : Graph n → Prop) (ha : 0 < prob (pi p) A)
    {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Set.Ioc (0:ℝ) 1)
    (he : ∀ i, (eventLaw (pi p) A ha).expect (R i) = v i / prob (pi p) A) :
    (∑ i, jump (depth (prob (pi p) A)) (depth (v i))^2) ≤ 2*budget C := by
  let s := -log (prob (pi p) A)
  let t := fun i => -log (v i)
  let w := fun i => (eventLaw (pi p) A ha).expect (R i)
  have hs : 0 ≤ s := neg_nonneg.mpr (log_nonpos ha.le (prob_le _ _))
  have ht (i) : 0 ≤ t i := neg_nonneg.mpr (log_nonpos (hv i).1.le (hv i).2)
  have hw (i) : 0 < w i := expect_pos _ (h.pos i)
  have hlog (i) : t i = s-log (w i) := by
    rw [show w i = _ from he i,log_div (hv i).1.ne' ha.ne']
    unfold s t
    ring
  choose u hu hcost using fun i => jump_cost hc hs (ht i) (hw i) (hlog i)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcost i
  rw [← Finset.mul_sum,← Finset.mul_sum] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+s)).mp
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (stars_control p h A ha hu) (budget_pos hc).le).trans
  change budget C * (2*s) ≤ _
  linarith only [budget_pos hc]

end NoiseFloor
end Visibility
