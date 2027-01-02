module
public import Visibility.FreshDataBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

variable {J K : Eval X} {C D : ℝ}

theorem excess_append (F : Eval X) :
    excess (W.append V) F P = excess W F P + condition W.kernel (excess V F) P := by
  rw [excess,W.append_condition,excess]
  simp only [condition,excess,expect_sub]
  ring

theorem excess_empty (F : Eval X) : excess (copies V 0) F P = 0 := by
  have hh (z : Fin 0 → Z) : P.posterior (copies V 0).kernel z = P := by
    apply weights_ext
    intro x
    have h (a) : ((copies V 0).kernel a).weight z = 1 := by
      change ∏ i : Fin 0, (V.kernel a).weight (z i) = (1:ℝ)
      simp
    have ho : (P.output (copies V 0).kernel).weight z = 1 := by
      change P.expect (fun x => ((copies V 0).kernel x).weight z) = _
      simp only [h,expect_const]
    have hu := P.bayes (copies V 0).kernel x z
    rwa [h,ho,one_mul,mul_one] at hu
  simp only [excess,condition,hh,expect_const,sub_self]

theorem excess_succ (F : Eval X) (k : ℕ) :
    excess (copies V (k+1)) F P = excess V F P + condition V.kernel (excess (copies V k) F) P := by
  rw [← excess_append,excess,← (split_copies V k).condition_eq]
  rfl

theorem excess_copies (h : ∀ Q, excess V J Q ≤ C*excess V K Q) (k : ℕ) :
    excess (copies V k) J P ≤ C*excess (copies V k) K P := by
  induction k generalizing P with
  | zero => rw [excess_empty,excess_empty,mul_zero]
  | succ k ih =>
    rw [excess_succ,excess_succ,mul_add]
    apply add_le_add (h P)
    rw [condition,condition,← expect_mul_left]
    exact expect_mono _ fun _ => ih _

theorem drift_copies (h : ∀ Q, excess V J Q ≤ C*excess V V.info Q) (k : ℕ) :
    drift P W (copies V k) J ≤ C*(fieldMean P (later W V k) V - fieldMean P W V) := by
  rw [drift,fieldMean,fieldMean,later,Side.append_condition,condition,condition,
    condition,← expect_sub,← expect_mul_left]
  exact expect_mono _ fun _ => excess_copies _ V h k

theorem history_control (h : Controls W (copies V k) J)
    (hc : ∀ Q, excess V J Q ≤ C*excess V V.info Q) :
    historyVariance P W (copies V k) ≤ C*(fieldMean P (later W V k) V-fieldMean P W V) :=
  (h P).trans (drift_copies P W V hc k)

def VarianceBound (C : ℝ) : Prop :=
  ∀ F : Y → ℝ, var (P.output W.kernel) F ≤ C*inputVariance P W F

theorem cost_control (h : Controls W (copies V k) J)
    (hc : ∀ Q, excess V J Q ≤ C*excess V V.info Q)
    (hd : 0 ≤ D) (hv : VarianceBound P (later W V k) D)
    (hb : ∀ x y, |V.direct x y| ≤ B) :
    costVariance P W V k ≤ D*(k*(2*B)^2 + C*(fieldMean P (later W V k) V-fieldMean P W V)) := by
  rw [← block_variance]
  exact (hv _).trans (mul_le_mul_of_nonneg_left
    ((response_split P W (copies V k)).trans
      (add_le_add (fresh_bound P W V hb k) (history_control P W V h hc))) hd)

end MarkFlow
end Visibility
