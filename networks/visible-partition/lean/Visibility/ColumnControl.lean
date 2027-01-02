module
public import Visibility.LabelChannel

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

variable [DecidableEq L] [Nonempty L] (H : Side L Y) (u : X → L)

theorem label_control (h : MomentBound H C) (hc : 0 ≤ C) :
    Controls (along H u) V (cost (indic u) (historyFactor (Fintype.card L) C)) := by
  intro Q
  apply (history_relative Q _ _).trans
  rw [drift_other,← expect_mul_left]
  apply expect_mono
  intro z
  have hh := retained_log (marginal Q u) H (marginal (Q.posterior V.kernel z) u) h hc
  simp only [along_output,logMovement]
  simp only [distanceSq,← along_posterior,Pin.weight] at hh
  exact hh

theorem control_columns (m : ℕ) (T : Fin m → Side X Y) (J : Fin m → Eval X)
    (h : ∀ i, Controls (T i) V (J i)) :
    Controls (Side.tensor T) V (fun S => ∑ i, J i S) := by
  induction m with
  | zero =>
    intro S
    have hz (x : X) (f : (Fin 0 → Y) → ℝ) : var ((Side.tensor T).kernel x) f = 0 := by
      rw [show f = fun _ => f (Fin.elim0) from funext fun _ =>
        congrArg f (Subsingleton.elim _ _)]
      simp [var,covariance]
    simp [historyVariance,hz,drift,condition,excess]
  | succ m ih =>
    have hh := Controls.append (T 0) V (Side.tensor (fun i : Fin m => T i.succ)) (h 0)
      (ih (fun i => T i.succ) (fun i => J i.succ) (fun i => h _))
    simpa only [Fin.sum_univ_succ] using
      Controls.iso _ V (Side.split_tensor T) hh

def pointBudget (L : Type*) [Fintype L] [DecidableEq L] (n : ℕ) (C : ℝ) : Eval (Labels n L) :=
  fun Q => ∑ i : Fin n, cost (indic (SBM.labelsAt n i)) (historyFactor (Fintype.card L) C) Q

theorem column_control (A : Side (Labels n L) Z) (h : MomentBound H C) (hc : 0 ≤ C) :
    Controls (H.column n) A (pointBudget L n C) :=
  control_columns A n (fun i => H.atLabel i)
    (fun i => cost (indic (SBM.labelsAt n i)) (historyFactor (Fintype.card L) C)) fun i =>
    label_control A H (SBM.labelsAt n i) h hc

end MarkFlow
end Visibility
