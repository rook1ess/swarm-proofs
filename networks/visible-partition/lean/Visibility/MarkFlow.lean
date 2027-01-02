module
public import Visibility.MarkSequence
public import Visibility.BernoulliSum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {a C : ℝ} {F G : Eval X}

def fieldPrice (a z : ℝ) := poissonAverage (charges P W V) (a*z)/a
def observed (a : ℝ) (F : Eval X) (z : ℝ) := poissonAverage (values P W V F) (a*z)

theorem field_zero (a : ℝ) : fieldPrice P W V a 0 = W.info P/a := by
  rw [fieldPrice,mul_zero,DegreeTest.at_zero,first_charge]

theorem observed_zero (a : ℝ) (F : Eval X) :
    observed P W V a F 0 = condition W.kernel F P := by
  rw [observed,mul_zero,DegreeTest.at_zero,first_value]

theorem charge_limit (hC : 0 ≤ C) (h : ∀ Q, |V.info Q| ≤ C) (k : ℕ) :
    |charges P W V k| ≤ (W.info P+C)*((k:ℝ)+1) := by
  induction k with
  | zero => rw [first_charge,abs_of_nonneg (W.info_pos P)];simp [hC]
  | succ k ih =>
    have he : |values P W V V.info k| ≤ C := abs_expect_le _ fun _ => h _
    rw [← sub_add_cancel (charges P W V (k+1)) (charges P W V k),more_charge]
    apply (abs_add_le _ _).trans
    push_cast
    linarith only [he,ih,W.info_pos P]

theorem field_deriv (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fieldPrice P W V a) (observed P W V a V.info z) z := by
  obtain ⟨B,hB,h⟩ := bound_exists V
  have hh := poissonAverage_hasDerivAt (charges P W V) (W.info P+B)
    (add_nonneg (W.info_pos P) hB) (charge_limit P W V hB h) (a*z)
  have he := (hh.comp z ((hasDerivAt_id' z).const_mul a)).div_const a
  simp only [more_charge,mul_one,mul_div_cancel_right₀ _ ha.ne'] at he
  exact he

theorem observed_deriv (a : ℝ) (hC : 0 ≤ C) (h : ∀ Q, |F Q| ≤ C) (z : ℝ) :
    HasDerivAt (observed P W V a F) (a*observed P W V a (excess V F) z) z := by
  have hu (k : ℕ) : |values P W V F k| ≤ C*((k:ℝ)+1) :=
    (abs_expect_le _ fun _ => h _).trans (le_mul_of_one_le_right hC (by simp))
  have hh := (poissonAverage_hasDerivAt (values P W V F) C hC hu (a*z)).comp z
    ((hasDerivAt_id' z).const_mul a)
  simp only [more_value,mul_one] at hh
  rw [mul_comm]; exact hh

theorem second_deriv (a z : ℝ) :
    HasDerivAt (observed P W V a V.info) (a*observed P W V a (excess V V.info) z) z := by
  obtain ⟨B,hB,h⟩ := bound_exists V
  exact observed_deriv P W V a hB h z

end MarkFlow
end Visibility
