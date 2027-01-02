module
public import Visibility.ConditionalVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

variable {A : Type*} [Fintype A] (R : Side X A)

theorem left_response (y : Y) (a : A) (z : Z) :
    response P (W.append R) V (y,a) z = response (P.posterior W.kernel y) R V a z := by
  rw [response,W.split_post]
  rfl

theorem right_response (y : Y) (a : A) (z : Z) :
    response P (W.append R) V (y,a) z = response (P.posterior R.kernel a) W V y z := by
  rw [response,(Side.Iso.comm W R).post]
  exact left_response P R V W a y z

theorem history_condition :
    condition W.kernel (fun Q => historyVariance Q R V) P =
    P.expect fun x => (V.kernel x).expect fun z =>
      (W.kernel x).expect fun y =>
      var (R.kernel x) (fun a => response (P.posterior W.kernel y) R V a z) := by
  rw [condition]
  unfold historyVariance
  rw [P.disintegrate W.kernel (fun x y => (V.kernel x).expect fun z =>
    var (R.kernel x) (fun a => response (P.posterior W.kernel y) R V a z))]
  exact expect_congr _ fun _ => swap_expect _ _ _

theorem history_append :
    historyVariance P (W.append R) V ≤
    condition W.kernel (fun Q => historyVariance Q R V) P +
    condition R.kernel (fun Q => historyVariance Q W V) P := by
  rw [history_condition,history_condition,← expect_add]
  apply expect_mono
  intro x
  rw [← expect_add]
  apply expect_mono
  intro z
  have he := product_bound (W.kernel x) (R.kernel x)
    (fun ya => response P (W.append R) V ya z)
  apply he.trans_eq
  apply congrArg₂ (· + ·)
  · simp only [left_response]
  · simp only [right_response]

def drift (J : Eval X) := condition W.kernel (excess V J) P

def Controls (J : Eval X) : Prop := ∀ Q : FiniteLaw X, historyVariance Q W V ≤ drift Q W V J

theorem drift_condition (J : Eval X) :
    condition W.kernel (fun Q => drift Q R V J) P = drift P (W.append R) V J :=
  (W.append_condition _ _ _).symm

theorem drift_reverse (J : Eval X) :
    condition R.kernel (fun Q => drift Q W V J) P = drift P (W.append R) V J := by
  rw [drift_condition];exact (Side.Iso.comm R W).condition_eq _ _

theorem Controls.append {J K : Eval X} (h : Controls W V J) (g : Controls R V K) :
    Controls (W.append R) V (fun Q => J Q+K Q) := by
  intro Q
  apply (history_append Q W V R).trans
  apply (add_le_add (Side.condition_mono Q W.kernel g) (Side.condition_mono Q R.kernel h)).trans_eq
  rw [drift_condition,drift_reverse,add_comm]
  simp only [drift,excess,condition,expect_add,expect_sub]
  ring

end MarkFlow
end Visibility
