module
public import Visibility.HistoryBatches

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

def halfLaw (p : FiniteLaw Y) (q : FiniteLaw Z) : FiniteLaw (Y ⊕ Z) where
  weight := Sum.elim (fun y => 2⁻¹*p.weight y) (fun z => 2⁻¹*q.weight z)
  nonneg s := by
    cases s with
    | inl y => exact mul_nonneg (by norm_num) (p.nonneg _)
    | inr z => exact mul_nonneg (by norm_num) (q.nonneg _)
  total := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,p.total,q.total]
    norm_num

def fair : Side X (Y ⊕ Z) where
  kernel x := halfLaw (W.kernel x) (V.kernel x)
  base := halfLaw W.base V.base
  positive x s := by
    cases s with
    | inl y => exact mul_pos (by norm_num) (W.positive _ _)
    | inr z => exact mul_pos (by norm_num) (V.positive _ _)
  full s := by
    cases s with
    | inl y => exact mul_pos (by norm_num) (W.full _)
    | inr z => exact mul_pos (by norm_num) (V.full _)

theorem fair_output :
    P.output (fair W V).kernel = halfLaw (P.output W.kernel) (P.output V.kernel) := by
  apply weights_ext
  intro s
  cases s with
  | inl y => exact P.expect_mul_left _ (fun x => (W.kernel x).weight y)
  | inr z => exact P.expect_mul_left _ (fun x => (V.kernel x).weight z)

theorem fair_given (s : Y ⊕ Z) :
    P.posterior (fair W V).kernel s =
      Sum.elim (P.posterior W.kernel) (P.posterior V.kernel) s := by
  apply weights_ext
  intro x
  apply mul_left_cancel₀ ((fair W V).output_pos P s).ne'
  rw [bayes,fair_output]
  cases s <;> simp only [fair,halfLaw,Sum.elim_inl,Sum.elim_inr,mul_assoc,bayes] <;> ring

theorem half_expect (p : FiniteLaw Y) (q : FiniteLaw Z) (f : Y ⊕ Z → ℝ) :
    (halfLaw p q).expect f =
      2⁻¹*p.expect (fun y => f (.inl y)) + 2⁻¹*q.expect (fun z => f (.inr z)) := by
  simp only [expect,halfLaw,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,mul_assoc]

theorem fair_condition (F : Eval X) :
    condition (fair W V).kernel F P =
      2⁻¹*condition W.kernel F P + 2⁻¹*condition V.kernel F P := by
  rw [condition,fair_output,half_expect]
  simp only [fair_given,Sum.elim_inl,Sum.elim_inr,condition]

theorem fair_info :
    (fair W V).info P = 2⁻¹*W.info P + 2⁻¹*V.info P := by
  rw [Side.info,price,KL,fair_output,half_expect]
  simp only [fair,halfLaw,Sum.elim_inl,Sum.elim_inr,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
  rfl

end MarkFlow
end Visibility
