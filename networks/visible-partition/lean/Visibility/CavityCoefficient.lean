module
public import Visibility.FullResidual

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

variable {D : ℝ}

omit [DecidableEq L] in
theorem test_norm (f : C(Msg L,ℝ)) : ‖W.kernelTest f‖ ≤ ‖f‖ :=
  ((W.kernelTest f).norm_le (norm_nonneg f)).mpr (fun u => W.test_max f u)

omit [DecidableEq L] in
theorem diagonal_nonneg (t b : ℝ) : 0 ≤ diagonalCost M t b := by
  have he : 0 ≤ M.scaleSum t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold diagonalCost listScale; positivity

omit [DecidableEq L] [NeZero n] in
theorem cap_nonneg (hp : 0 < ρ) (hD : 0 ≤ D) :
    0 ≤ cavityCap M t b ρ n D := by
  have he : 0 ≤ M.scaleSum t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := diagonal_nonneg M t b
  unfold cavityCap burdenCap; positivity

omit [DecidableEq L] [NeZero n] in
theorem cap_bound (hp : 0 < ρ) (hD : 0 ≤ D) :
    cavityCap M t b ρ n D ≤ cavityCap M t b ρ 1 1 * (1/n+D) := by
  have he : 0 ≤ M.scaleSum t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := diagonal_nonneg M t b
  have hn : (1:ℝ)/n ≤ 1/n+D := le_add_of_nonneg_right hD
  have hD' : D ≤ 1/n+D := le_add_of_nonneg_left (by positivity)
  unfold cavityCap burdenCap
  rw [Nat.cast_one,div_one,div_one,add_mul]
  apply add_le_add
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hn hd
  rw [mul_assoc (_ * (Fintype.card L:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div,mul_one,add_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add (mul_le_mul_of_nonneg_left hD' (by positivity))
  rw [div_eq_mul_one_div,mul_assoc (_ * (Fintype.card L:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)

theorem inverse_sqrt (hD : 0 ≤ D) (n : ℕ) [NeZero n] :
    1/((n:ℝ)+1) ≤ √(1/n+D) ∧ (1/((n:ℝ)+1))^2 ≤ √(1/n+D) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hh := div_le_div_of_nonneg_left zero_le_one hp (le_add_of_nonneg_right zero_le_one)
  have hu : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hi : (1/((n:ℝ)+1))^2 ≤ 1/((n:ℝ)+1) := by
    rw [sq];exact mul_le_of_le_one_right (by positivity) hu
  have hv := (Real.le_sqrt (by positivity : 0 ≤ 1/((n:ℝ)+1))
    (by positivity : 0 ≤ 1/(n:ℝ)+D)).mpr (hi.trans (hh.trans (le_add_of_nonneg_right hD)))
  exact ⟨hv,hi.trans hv⟩

theorem cap_sqrt {A R x : ℝ} (_h : 0 ≤ x) (hr : 0 ≤ R) (he : A ≤ R*x) :
    √A ≤ √R*√x := (sqrt_le_sqrt he).trans_eq (sqrt_mul hr x)

end Side
end Visibility
