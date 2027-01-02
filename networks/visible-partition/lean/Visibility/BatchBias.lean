module
public import Visibility.BatchSandwich

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

theorem terminal_price (Q : FiniteLaw X) (k : ℕ) :
    (copies V k).info Q ≤ k * condition (copies V k).kernel V.info Q := by
  have he := Side.tensor_upper (fun _ : Fin k => V) Q
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,condition,
    expect_mul_left] at he
  exact he

theorem mean_rises (k : ℕ) :
    fieldMean P W V ≤ fieldMean P (later W V k) V := by
  rw [fieldMean,fieldMean,later,Side.append_condition]
  exact Side.condition_mono P W.kernel fun Q => V.info_mono Q _

theorem bill_slope (k : ℕ) :
    k*fieldMean P W V ≤ bill P W V k ∧ bill P W V k ≤ k*fieldMean P (later W V k) V := by
  rw [fieldMean,fieldMean,later,Side.append_condition,bill,condition,condition,condition,
    ← expect_mul_left,← expect_mul_left]
  exact ⟨expect_mono _ fun _ => initial_score _ _ _,expect_mono _ fun _ => terminal_price _ _ _⟩

def variation (k : ℕ) := fieldMean P (later (later W V k) V k) V - fieldMean P W V

theorem block_bias (k : ℕ) :
    let H := later W V k
    let c := k*fieldMean P H V
    (bill P W V k-c)^2 ≤ (k:ℝ)^2 * variation P W V k ^ 2 ∧
    (bill P H V k-c)^2 ≤ (k:ℝ)^2 * variation P W V k ^ 2 := by
  intro H c
  have he := bill_slope P W V k
  have hf := bill_slope P H V k
  have ha := mul_le_mul_of_nonneg_left (mean_rises P W V k) (Nat.cast_nonneg k (α := ℝ))
  have hb := mul_le_mul_of_nonneg_left (mean_rises P H V k) (Nat.cast_nonneg k (α := ℝ))
  have hu : (k:ℝ)^2 * variation P W V k ^ 2 =
      ((k:ℝ)*fieldMean P (later H V k) V - k*fieldMean P W V)^2 := by
    rw [← mul_pow,variation,mul_sub]
  rw [hu]
  dsimp only [c,H] at *
  constructor <;> apply sq_le_sq.mpr <;> apply le_trans _ (le_abs_self _) <;>
    apply abs_le.mpr <;> constructor <;> linarith only [he.1,he.2,hf.1,hf.2,ha,hb]

end MarkFlow
end Visibility
