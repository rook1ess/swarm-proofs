module
public import Visibility.MarkMixture

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

def program (k : ℕ) := W.append (Side.tensor fun _ : Fin k => V)

def advance (k : ℕ) : ((program W V k).append V).Iso (program W V (k+1)) := by
  let R := Side.tensor fun _ : Fin k => V
  exact (Side.Iso.assoc W R V).trans ((Side.Iso.refl W).prod
    ((Side.Iso.comm R V).trans (Side.split_tensor (fun _ : Fin (k+1) => V))))

def charges (k : ℕ) := (program W V k).info P
def values (F : Eval X) (k : ℕ) := condition (program W V k).kernel F P
def excess (F : Eval X) : Eval X := fun Q => condition V.kernel F Q-F Q

theorem more_charge (k : ℕ) :
    charges P W V (k+1)-charges P W V k = values P W V V.info k := by
  rw [charges,← (advance W V k).info_eq,Side.append_info,charges,add_sub_cancel_left]
  rfl

theorem more_value (F : Eval X) (k : ℕ) :
    values P W V F (k+1)-values P W V F k = values P W V (excess V F) k := by
  rw [values,← (advance W V k).condition_eq,Side.append_condition]
  simp only [excess,values,condition,expect_sub]

theorem first_charge : charges P W V 0 = W.info P := by
  unfold charges program
  rw [Side.append_info]
  simp only [condition,Side.empty_tensor,expect_const,add_zero]

theorem first_value (F : Eval X) : values P W V F 0 = condition W.kernel F P := by
  let R := Side.tensor fun _ : Fin 0 => V
  have he (Q : FiniteLaw X) (y : Fin 0 → Z) : Q.posterior R.kernel y = Q := by
    apply weights_ext
    intro x
    have h (a) : (R.kernel a).weight y = 1 := by
      change ∏ i : Fin 0, (V.kernel a).weight (y i) = (1:ℝ)
      simp
    have ho : (Q.output R.kernel).weight y = 1 := by
      change Q.expect (fun x => (R.kernel x).weight y) = _
      simp only [h,expect_const]
    have hh := Q.bayes R.kernel x y
    rwa [h,ho,one_mul,mul_one] at hh
  change condition (W.append R).kernel F P = _
  rw [Side.append_condition]
  simp only [condition,he,expect_const]

theorem bound_exists (V : Side X Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : FiniteLaw X, |V.info Q| ≤ C := by
  let f := fun x => KL (V.kernel x) V.base
  refine ⟨∑ x, |f x|, Finset.sum_nonneg fun _ _ => abs_nonneg _,fun Q => ?_⟩
  rw [abs_of_nonneg (V.info_pos Q)]
  apply (V.upper_true Q).trans
  apply le_trans _ (Q.expect_const _).le
  exact Q.expect_mono fun x => (le_abs_self (f x)).trans
    (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))

end MarkFlow
end Visibility
