module
public import Visibility.RiskBudget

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

variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)

def gatedLaw (Q : FiniteLaw Y) : FiniteLaw (Y ⊕ Unit) where
  weight := Sum.elim (fun y => p*Q.weight y) (fun _ => 1-p)
  nonneg s := by
    cases s with
    | inl y => exact mul_nonneg hp.1.le (Q.nonneg _)
    | inr u => exact sub_nonneg.mpr hp.2.le
  total := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,Q.total]
    simp

def gate : Side X (Y ⊕ Unit) where
  kernel x := gatedLaw hp (W.kernel x)
  base := gatedLaw hp W.base
  positive x s := by
    cases s with
    | inl y => exact mul_pos hp.1 (W.positive _ _)
    | inr u => exact sub_pos.mpr hp.2
  full s := by
    cases s with
    | inl y => exact mul_pos hp.1 (W.full _)
    | inr u => exact sub_pos.mpr hp.2

theorem gate_output : P.output (gate W hp).kernel = gatedLaw hp (P.output W.kernel) := by
  apply weights_ext
  intro s
  cases s with
  | inl y => exact P.expect_mul_left _ (fun x => (W.kernel x).weight y)
  | inr z => exact P.expect_const _

theorem gate_given (s : Y ⊕ Unit) :
    P.posterior (gate W hp).kernel s =
      Sum.elim (P.posterior W.kernel) (fun _ => P) s := by
  apply weights_ext
  intro x
  apply mul_left_cancel₀ ((gate W hp).output_pos P s).ne'
  rw [bayes,gate_output]
  cases s <;> simp only [gate,gatedLaw,Sum.elim_inl,Sum.elim_inr,mul_assoc,bayes] <;> ring

theorem gate_expect (q : FiniteLaw Y) (f : Y ⊕ Unit → ℝ) :
    (gatedLaw hp q).expect f = p*q.expect (fun y => f (.inl y))+(1-p)*f (.inr ()) := by
  simp [expect,gatedLaw,Fintype.sum_sum_type,Finset.mul_sum,mul_assoc]

theorem gate_condition (F : Eval X) :
    condition (gate W hp).kernel F P = p*condition W.kernel F P+(1-p)*F P := by
  rw [condition,gate_output,gate_expect]
  simp only [gate_given,Sum.elim_inl,Sum.elim_inr,condition]

theorem gate_true (y : Y) : (gate W hp).score P (.inl y) = W.score P y := by
  rw [Side.score,gate_output]
  exact congrArg log (mul_div_mul_left _ _ hp.1.ne')

theorem gate_false : (gate W hp).score P (.inr ()) = 0 := by
  rw [Side.score,gate_output]
  exact (congrArg log (div_self (sub_pos.mpr hp.2).ne')).trans log_one

theorem gate_info : (gate W hp).info P = p * W.info P := by
  rw [← Side.score_mean,gate_output,gate_expect]
  simp only [gate_true,gate_false,mul_zero,add_zero,Side.score_mean]

theorem gate_risk (h : ∀ x y, |W.direct x y| ≤ B) : ScoreRisk (gate W hp) (p*B^2) := by
  intro Q x
  apply (covariance_le _ _ 0).trans
  change (gatedLaw hp (W.kernel x)).expect _ ≤ _
  rw [gate_expect]
  simp only [sub_zero,gate_true,gate_false,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ hp.1.le
  apply le_trans _ ((W.kernel x).expect_const _).le
  exact expect_mono _ fun y => by
    rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (score_bounded Q W h y) _

end MarkFlow
end Visibility
