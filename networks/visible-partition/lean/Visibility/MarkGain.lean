module
public import Visibility.PairProbeBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

def intensity (W : Side X Y) (y : Y) (x : X) := (W.kernel x).weight y / W.base.weight y

omit [Fintype X] in
theorem intensity_pos (y : Y) (x : X) : 0 < intensity W y x :=
  div_pos (W.positive _ _) (W.full _)

omit [Fintype X] in
theorem intensity_weight (y : Y) (x : X) :
    W.base.weight y * intensity W y x = (W.kernel x).weight y :=
  mul_div_cancel₀ _ (W.full y).ne'

theorem intensity_mean (y : Y) :
    W.base.weight y*P.expect (intensity W y) = (P.output W.kernel).weight y := by
  rw [← expect_mul_left]
  exact expect_congr P (intensity_weight W y)

theorem intensity_shift (f : X → ℝ) (y : Y) :
    P.expect (intensity W y)*((P.posterior W.kernel y).expect f - P.expect f) =
      P.covariance (intensity W y) f := by
  rw [mul_sub,covariance]
  congr 1
  apply mul_left_cancel₀ (W.full y).ne'
  rw [← mul_assoc,intensity_mean]
  simp only [expect,Finset.mul_sum,← mul_assoc,bayes]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (W.base.weight y),mul_assoc _ _ (intensity W y x),intensity_weight]

theorem movement_cell (f : X → ℝ) (y : Y) :
    (P.output W.kernel).weight y * movement P W f y =
    W.base.weight y*(P.covariance (intensity W y) f ^ 2 / P.expect (intensity W y)) := by
  have hp := P.expect_pos (intensity_pos W y)
  rw [← intensity_shift,← intensity_mean,movement,mul_pow]
  field_simp

def Band (W : Side X Y) (d b : ℝ) := ∀ y x, intensity W y x ∈ Set.Icc d b

theorem gain_upper {d b : ℝ} (hd : 0 < d) (h : Band W d b) (f : X → ℝ) :
    excess W (value f) P ≤ d⁻¹ * W.base.expect (fun y => P.covariance (intensity W y) f ^ 2) := by
  rw [change_value,expect,← expect_mul_left,expect]
  apply Finset.sum_le_sum
  intro y _
  rw [movement_cell,← div_eq_inv_mul]
  have hh : d ≤ P.expect (intensity W y) :=
    (P.expect_const _).symm.le.trans (P.expect_mono fun x => (h y x).1)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hd hh) (W.full y).le

variable (H : Side L Y) [NeZero n] (Q : FiniteLaw (Labels n L))

theorem site_gain {d b : ℝ} (hd : 0 < d) (h : Band H d b) (f : Labels n L → ℝ) :
    excess (site H n) (value f) Q ≤
      d⁻¹*H.base.expect (fun y => (uniform (Fin n)).expect fun i =>
        Q.covariance (fun x => intensity H y (x i)) f ^ 2) := by
  rw [excess,site,randomMark,mixture_condition]
  conv_lhs => rhs; rw [← (uniform (Fin n)).expect_const (value f Q)]
  rw [← expect_sub,swap_expect H.base,← expect_mul_left]
  exact expect_mono _ fun i => gain_upper Q (along H (SBM.labelsAt n i)) hd
    (fun y x => h y (x i)) f

end MarkFlow
end Visibility
