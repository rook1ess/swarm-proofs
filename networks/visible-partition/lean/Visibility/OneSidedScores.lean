module
public import Visibility.TerminalForecast

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

def blockLoss (k : ℕ) (c : ℝ) :=
  (P.output (copies W k).kernel).expect fun z => ((copies W k).score P z - c)^2

theorem forward_loss (k : ℕ) (c : ℝ) :
    (max (k*W.info P-c) 0)^2 ≤ blockLoss P W k c := by
  apply le_trans _ (sq_expect_le_expect_sq (P.output (copies W k).kernel)
    (fun z => (copies W k).score P z-c))
  rw [expect_sub,expect_const,Side.score_mean]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_sub (initial_score P W k) (le_refl c)).trans (le_abs_self _))
    (abs_nonneg _)

theorem negative_part {a b d : ℝ} (h : b-a ≤ d) (c : ℝ) :
    (max (c-a) 0)^2 ≤ 2*(b-c)^2 + 2*d^2 := by
  rcases le_total (c-a) 0 with he|he
  · rw [max_eq_right he,zero_pow (by decide : 2 ≠ 0)];positivity
  rw [max_eq_left he]
  apply (pow_le_pow_left₀ he (show c-a ≤ c-b+d by linarith only [h]) 2).trans
  linarith only [sq_nonneg (c-b-d)]

theorem backward_loss (h : ∀ x y, |W.direct x y| ≤ B) (k : ℕ) (c : ℝ) :
    condition (copies W k).kernel (fun Q => (max (c-k*W.info Q) 0)^2) P ≤
    2*blockLoss P W k c + 2*(k*B^2) := by
  let R := copies W k
  have he (z) : R.score P z - k*W.info (P.posterior R.kernel z) ≤ finalError P W k z :=
    terminal_score P W _ k z
  apply (expect_mono (P.output R.kernel) fun z => negative_part (he z) c).trans
  rw [expect_add,expect_mul_left,expect_mul_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (final_square P W h k) zero_le_two)

end MarkFlow
end Visibility
