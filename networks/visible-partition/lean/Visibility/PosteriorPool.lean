module
public import Visibility.SideGraph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace Pin
variable {X Y A L I : Type*} [Fintype X] [Fintype Y] [Fintype L]
    [Fintype A] [DecidableEq A] [Fintype I]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X) (K : X → FiniteLaw Y)

def poolNext (F : FiniteLaw X → Law L) (Q : FiniteLaw X) : Law L :=
  pooled p fun i => pooled (marginal Q (V i)) fun a => F (given Q (V i) a)

def poolStep (k : ℕ) (F : FiniteLaw X → Law L) := (poolNext p V)^[k] F

theorem pool_step (F : FiniteLaw X → Law L) (k : ℕ) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(poolStep p V k F P).toMeasure =
      steps p V k (fun Q => ∫ u, f u ∂(F Q).toMeasure) P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [poolStep,Function.iterate_succ_apply',poolNext,Pin.succ,Pin.next,pooled_eval _ _ hf]
    exact expect_congr _ fun i => (pooled_eval _ _ hf).trans (expect_congr _ fun _ => ih _)

variable (m : ℕ) [NeZero m]

def poolPins (F : FiniteLaw X → Law L) (Q : FiniteLaw X) :=
  pooled (uniform (Fin m)) fun k => poolStep p V k.val F Q

theorem pool_pins (F : FiniteLaw X → Law L) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(poolPins p V m F P).toMeasure =
      randomPins p V m (fun Q => ∫ u, f u ∂(F Q).toMeasure) P := by
  rw [poolPins,pooled_eval _ _ hf,expect_uniform,Fintype.card_fin,randomPins]
  simp only [pool_step p V P F _ hf]
  rw [Finset.sum_range]

def poolCondition (F : FiniteLaw X → Law L) (P : FiniteLaw X) :=
  pooled (P.output K) fun y => F (P.posterior K y)

theorem pool_condition (F : FiniteLaw X → Law L) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(poolCondition K F P).toMeasure =
      condition K (fun Q => ∫ u, f u ∂(F Q).toMeasure) P :=
  pooled_eval _ _ hf

end Pin

namespace Side
open Pin
variable {L Y : Type*} [Fintype L] [Fintype Y] [DecidableEq L]
    (W : Side L Y) (M : SBM L) (t : ℝ) (m n : ℕ) [NeZero m] [NeZero n]

def meanLaw : Law L :=
  poolCondition (W.column n).kernel
    (poolPins (uniform (Fin n)) (SBM.labelsAt n) m (poolCondition (M.channel t) SBM.emp))
    (M.iid n)

theorem mean_eval {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(W.meanLaw M t m n).toMeasure =
      W.observe M (n := n) t m (fun Q => ∫ u, f u ∂(SBM.emp Q).toMeasure) := by
  rw [meanLaw,pool_condition _ _ _ hf,observe,sample]
  unfold condition
  apply expect_congr
  intro y
  dsimp only
  rw [pool_pins _ _ _ _ _ hf]
  simp only [pool_condition _ _ _ hf,condition]

theorem mean_probe (v : Msg L) :
    M.probe (W.meanLaw M t m n) v = W.observe M (n := n) t m (fun Q => M.probe (SBM.emp Q) v) :=
  W.mean_eval M t m n (M.log_link_cont v)

theorem mean_average {Z : Type*} [Fintype Z] (U : Side L Z) :
    U.average (W.meanLaw M t m n) =
      W.observe M (n := n) t m (fun Q => U.average (SBM.emp Q)) :=
  W.mean_eval M t m n U.cost_cont

end Side
end Visibility
