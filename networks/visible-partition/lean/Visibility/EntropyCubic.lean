module
public import Visibility.PathTransfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b x y z δ : ℝ}


/-- Twice the residual of the trapezoidal rule for the logarithm. -/
def trapezoid (x y : ℝ) := (x+y)*(log x-log y)-2*(x-y)

theorem trapezoid_swap (x y : ℝ) : trapezoid x y = -trapezoid y x := by
  unfold trapezoid
  ring

theorem trapezoid_deriv (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u => trapezoid u y) (Λ (x/y)/(x/y)) x := by
  have h := (((hasDerivAt_id' x).add_const y).mul
    ((hasDerivAt_log hx.ne').sub_const (log y))).sub
    (((hasDerivAt_id' x).sub_const y).const_mul 2)
  convert h using 1 <;> try rfl
  rw [Λ,log_div hx.ne' hy.ne']
  field_simp
  ring

theorem trapezoid_right (hd : 0 < d) (hy : d ≤ y) (hx : y < x) :
    |trapezoid x y| ≤ (x-y)^3/d^2 := by
  have hy' := hd.trans_le hy
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun z => trapezoid z y)
    (fun z => Λ (z/y)/(z/y)) hx
    (fun z hz => (trapezoid_deriv (hy'.trans_le hz.1) hy').continuousAt.continuousWithinAt)
    (fun z hz => trapezoid_deriv (hy'.trans hz.1) hy')
  have hp := hy'.trans hu.1
  have hq := div_pos hp hy'
  have hz : trapezoid y y = 0 := by simp [trapezoid]
  rw [hz,sub_zero,eq_div_iff (sub_pos.mpr hx).ne'] at he
  have hc : Λ (u/y)/(u/y) ≤ (x-y)^2/d^2 := calc
    _ ≤ (u/y-1)^2/(u/y) := div_le_div_of_nonneg_right (Λ_upper hq) hq.le
    _ = (u-y)^2/(u*y) := by field_simp
    _ ≤ (x-y)^2/(u*y) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.le) (sub_le_sub hu.2.le (le_refl y)) 2)
      (mul_pos hp hy').le
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by rw [sq];exact mul_le_mul (hy.trans hu.1.le) hy hd.le hp.le)
  rw [← he,abs_of_nonneg (mul_nonneg (div_nonneg (Λ_nonneg hq) hq.le) (sub_nonneg.mpr hx.le))]
  apply (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx.le)).trans_eq
  rw [div_mul_eq_mul_div,pow_succ (x-y) 2]

theorem trapezoid_bound (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |trapezoid x y| ≤ |x-y|^3/d^2 := by
  rcases lt_trichotomy y x with h|rfl|h
  · rw [abs_of_pos (sub_pos.mpr h)];exact trapezoid_right hd hy h
  · simp [trapezoid]
  rw [trapezoid_swap,abs_neg,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
  exact trapezoid_right hd hx h

end Walk
end Visibility
