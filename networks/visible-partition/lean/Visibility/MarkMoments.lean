module
public import Visibility.MarkFlow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {a z C D : ℝ} {F G : Eval X}

def Limited (F : Eval X) := ∃ B, 0 ≤ B ∧ ∀ Q, |F Q| ≤ B

theorem Limited.const (c : ℝ) : Limited (X := X) (fun _ => c) :=
  ⟨|c|,abs_nonneg _,fun _ => le_rfl⟩

theorem Limited.difference (h : Limited F) : Limited (excess V F) := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B+B,by positivity,fun Q =>
    (abs_sub _ _).trans (add_le_add (abs_expect_le _ fun _ => h _) (h Q))⟩

theorem sum_values (h : Limited F) (a z : ℝ) :
    HasSum (fun k => pois (a*z) k*values P W V F k) (observed P W V a F z) := by
  obtain ⟨B,hB,h⟩ := h
  have hu : DegreeTest.Growth (values P W V F) B := fun k =>
    (abs_expect_le _ fun _ => h _).trans
      (le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num)))
  exact hu.has_sum _

theorem observed_compare (ha : 0 ≤ a) (hz : 0 ≤ z) (h : Limited F) (g : Limited G)
    (he : ∀ Q, C*F Q ≤ D*G Q) :
    C*observed P W V a F z ≤ D*observed P W V a G z := by
  apply hasSum_le _ ((sum_values P W V h a z).mul_left C) ((sum_values P W V g a z).mul_left D)
  intro k
  rw [mul_left_comm C,mul_left_comm D]
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg (mul_nonneg ha hz) k)
  rw [values,values,condition,condition,← expect_mul_left,← expect_mul_left]
  exact expect_mono _ fun _ => he _

theorem observed_const (a z c : ℝ) : observed P W V a (fun _ => c) z = c := by
  have hh := sum_values P W V (Limited.const c) a z
  simp only [values,condition,expect_const] at hh
  exact hh.unique (by simpa using (pois_total (a*z)).mul_right c)

theorem observed_nonneg (ha : 0 ≤ a) (hz : 0 ≤ z) (h : Limited F) (he : ∀ Q, 0 ≤ F Q) :
    0 ≤ observed P W V a F z := by
  have hh := observed_compare P W V ha hz (Limited.const 0) h
    (C := 1) (D := 1) (fun Q => by rw [one_mul,one_mul]; exact he Q)
  simpa only [one_mul,observed_const] using hh

theorem observed_le (ha : 0 ≤ a) (hz : 0 ≤ z) (h : Limited F) (he : ∀ Q, F Q ≤ C) :
    observed P W V a F z ≤ C := by
  have hh := observed_compare P W V ha hz h (Limited.const C)
    (C := 1) (D := 1) (fun Q => by rw [one_mul,one_mul]; exact he Q)
  simpa only [one_mul,observed_const] using hh

end MarkFlow
end Visibility
