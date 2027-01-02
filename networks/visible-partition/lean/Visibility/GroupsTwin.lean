module
public import Visibility.TransferKL
public import Visibility.ExperimentChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Two models observed through the same outputs. The data come from the first
model; the second one is only used to compute its own posterior. -/

namespace Twin
open Pin Real
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A quantity depending on the two posteriors. -/
abbrev Pair (X : Type*) [Fintype X] := FiniteLaw X → FiniteLaw X → ℝ

def twin (K K' : X → FiniteLaw Y) (F : Pair X) : Pair X := fun P Q =>
  (P.output K).expect fun y => F (P.posterior K y) (Q.posterior K' y)

def cost (K K' : X → FiniteLaw Y) : Pair X := fun P Q => KL (P.output K) (Q.output K')

section
variable (K K' : X → FiniteLaw Y) {F G : Pair X} (P Q : FiniteLaw X)

theorem twin_mono (h : ∀ P Q, F P Q ≤ G P Q) : twin K K' F P Q ≤ twin K K' G P Q :=
  expect_mono _ fun _ => h _ _

theorem twin_add : twin K K' (fun P Q => F P Q+G P Q) P Q =
    twin K K' F P Q+twin K K' G P Q := expect_add _ _ _

theorem twin_sub : twin K K' (fun P Q => F P Q-G P Q) P Q =
    twin K K' F P Q-twin K K' G P Q := expect_sub _ _ _

theorem twin_mul (c : ℝ) : twin K K' (fun P Q => c*F P Q) P Q = c*twin K K' F P Q :=
  expect_mul_left _ _ _

theorem twin_const (c : ℝ) : twin K K' (fun _ _ => c) P Q = c := expect_const _ _

theorem twin_sum {I : Type*} (s : Finset I) (F : I → Pair X) :
    twin K K' (fun P Q => ∑ i ∈ s, F i P Q) P Q = ∑ i ∈ s, twin K K' (F i) P Q :=
  expect_sum _ _ _

theorem twin_nonneg (h : ∀ P Q, 0 ≤ F P Q) : 0 ≤ twin K K' F P Q :=
  expect_nonneg _ fun _ => h _ _

/-- A quantity of the first posterior alone is an ordinary conditional mean. -/
theorem twin_left (F : Eval X) : twin K K' (fun P _ => F P) P Q = condition K F P := rfl

end

variable (W W' : Side X Y) (V V' : Side X Z) (P Q : FiniteLaw X)

theorem twin_append (F : Pair X) :
    twin (W.append V).kernel (W'.append V').kernel F P Q =
      twin W.kernel W'.kernel (twin V.kernel V'.kernel F) P Q := by
  rw [twin,expect,Fintype.sum_prod_type,twin,expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [twin,expect,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by
    rw [W.split_output,W.split_post,W'.split_post,mul_assoc]

theorem twin_comm (F : Pair X) :
    twin W.kernel W'.kernel (twin V.kernel V'.kernel F) P Q =
      twin V.kernel V'.kernel (twin W.kernel W'.kernel F) P Q := by
  simp only [twin,expect,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [path_swap P W.kernel V.kernel y z,
    same_given P W.kernel V.kernel y z (mul_pos (W.output_pos _ _) (V.output_pos _ _)).ne',
    same_given Q W'.kernel V'.kernel y z (mul_pos (W'.output_pos _ _) (V'.output_pos _ _)).ne']

/-- Chain rule for the relative entropy between the two observed laws. -/
theorem cost_append : cost (W.append V).kernel (W'.append V').kernel P Q =
    cost W.kernel W'.kernel P Q +
      twin W.kernel W'.kernel (cost V.kernel V'.kernel) P Q := by
  rw [cost,KL,expect,Fintype.sum_prod_type,cost,KL,twin,← expect_add,expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hp := (W.output_pos P y).ne'
  have hq := (W'.output_pos Q y).ne'
  have h (z : Z) : (P.output (W.append V).kernel).weight (y,z) *
      log ((P.output (W.append V).kernel).weight (y,z) /
        (Q.output (W'.append V').kernel).weight (y,z)) =
      (P.output W.kernel).weight y * (((P.posterior W.kernel y).output V.kernel).weight z *
        (log ((P.output W.kernel).weight y / (Q.output W'.kernel).weight y) +
         log (((P.posterior W.kernel y).output V.kernel).weight z /
          ((Q.posterior W'.kernel y).output V'.kernel).weight z))) := by
    have hu := (V.output_pos (P.posterior W.kernel y) z).ne'
    have hv := (V'.output_pos (Q.posterior W'.kernel y) z).ne'
    rw [W.split_output,W'.split_output,mul_div_mul_comm,
      log_mul (div_ne_zero hp hq) (div_ne_zero hu hv),mul_assoc]
  rw [Finset.sum_congr rfl fun z _ => h z,← Finset.mul_sum]
  congr 1
  change expect _ _ = _
  rw [expect_add,expect_const]
  rfl

theorem cost_nonneg : 0 ≤ cost W.kernel W'.kernel P Q :=
  kl_nonneg (W.output_pos P) (W'.output_pos Q)

/-- A common experiment on a common law costs nothing. -/
theorem cost_self (K : X → FiniteLaw Y) : cost K K P P = 0 := by
  unfold cost KL
  have h (y : Y) : (P.output K).weight y *
      log ((P.output K).weight y/(P.output K).weight y) = 0 := by
    rcases eq_or_ne ((P.output K).weight y) 0 with h|h
    · rw [h,zero_mul]
    · rw [div_self h,log_one,mul_zero]
  exact Finset.sum_eq_zero fun y _ => h y

/-- An event of the data that is very unlikely in the second model. -/
theorem twin_event {A : Y → Prop} {u : ℝ} (hu : 0 < u)
    (h : Visibility.prob (Q.output W'.kernel) A ≤ exp (-u)) :
    Visibility.prob (P.output W.kernel) A ≤ (cost W.kernel W'.kernel P Q+1)/u := by
  have he := event_kl (W.output_pos P) (W'.output_pos Q) A u
  have hh := mul_le_mul_of_nonneg_left h (exp_pos u).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hh
  exact (le_div_iff₀' hu).mpr (he.trans (add_le_add le_rfl hh))

end Twin
end Visibility
