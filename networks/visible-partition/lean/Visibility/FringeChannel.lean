module
public import Visibility.HeldPerformance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout Astra.Binary
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {k m : ℕ} {s t : ℝ}

theorem observe_fringe (h : t/(↑(k+m:ℕ):ℝ) = s/k) (x : Labels (k+m) L)
    (f : Graph k → Fans k m → Graph m → ℝ) :
    (M.channel t x).expect (fun g => f (views k m g).1 (views k m g).2.1 (views k m g).2.2) =
    (M.channel s (rows k m L x).1).expect fun g =>
      (M.panel s (rows k m L x).1 (rows k m L x).2).expect fun v =>
        (M.fringe (s/k) (rows k m L x).2).expect (f g v) := by
  rw [expect,← (views k m).symm.sum_comp,Fintype.sum_prod_type,expect]
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_prod_type,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [M.channel_blocks h,(views k m).apply_symm_apply,expect,mul_assoc,Finset.mul_sum]

def freshGraph (m : ℕ) (s : ℝ) (x : Labels k L) :=
  (M.spokes m s x).bind (fun v => M.fringe (s/k) (fun i => (v i).1))

/-- Retain the edges among the fresh vertices, conditioning on all their stars.
The training graph can be used for arbitrary selection before this step. -/
theorem train_fringe (h : t/(↑(k+m:ℕ):ℝ) = s/k)
    (F : Sample k L → Batch L k m × Graph m → ℝ) :
    (M.joint (k+m) t).expect (fun z =>
      F (observeSample (k := k) (m := m) z).1
        ((observeSample (k := k) (m := m) z).2,(views k m z.2).2.2)) =
    (M.joint k s).expect (fun z => (M.freshGraph m s z.1).expect (F z)) := by
  let T := fun (z : Sample k L) (v : Batch L k m) =>
    (M.fringe (s/k) (fun i => (v i).1)).expect fun r => F z (v,r)
  simp only [freshGraph,expect_bind]
  rw [← M.train_holdout h T]
  rw [Model.joint,expect_bind,expect_bind]
  apply expect_congr
  intro x
  let f := fun (g : Graph k) (v : Fans k m) (r : Graph m) =>
    F ((rows k m L x).1,g) ((fun i => ((rows k m L x).2 i,v i)),r)
  exact (M.observe_fringe h x f).trans
    (M.observe_blocks h x (fun g v => (M.fringe (s/k) (rows k m L x).2).expect (f g v))).symm

end SBM
end Visibility
