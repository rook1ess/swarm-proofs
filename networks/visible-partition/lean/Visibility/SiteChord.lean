module
public import Visibility.ChordSeries

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)


theorem site_pivot (hm : M.HasPrior μ) (hn : M.HasPrior ν) (t : ℝ) (k : ℕ) :
    Pivot μ ν (W.node M t (k := k+1)) (M.test t (W.kernelTest (probeGap M μ ν))) := by
  intro i v
  rw [W.node_increment M hn,W.node_increment M hm,add_sub_add_left_eq_sub,
    ← W.transfer,← W.transfer,← expect_sub,joint_test]
  apply expect_congr
  intro y
  rw [← mul_sub]
  rfl

theorem site_moment (ht : 0 ≤ t) (μ : Law L) :
    Moment μ t (fun _ v => W.node M t v) (W.psi M t μ) :=
  ⟨fun _ => W.node_cont M t,W.site_sum M ht μ⟩

theorem site_chord (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) :
    W.psi M t ν-W.psi M t μ = t*Star.eval (probeGap M μ ν) (middle M W ht hm hn) :=
  marked_increment M W ht hm hn _ (site_moment M W ht μ) (site_moment M W ht ν)
    (site_pivot M W hm hn t)

theorem middle_eval (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (f : C(Msg L,ℝ)) : Star.eval f (middle M W ht hm hn) =
    ∫ s, Star.eval f (onChord M W ht hm hn s) ∂interval :=
  WeakFamily.eval _ f

theorem potential_chord (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν) :
    W.potential M t ν-W.potential M t μ =
      t*(M.coupling (middle M W ht hm hn) ν - M.coupling (middle M W ht hm hn) μ -
        (M.H ν-M.H μ)) := by
  have he : Star.eval (probeGap M μ ν) (middle M W ht hm hn) =
      M.coupling (middle M W ht hm hn) ν - M.coupling (middle M W ht hm hn) μ :=
    integral_sub (compact_int (M.probe_cont ν)) (compact_int (M.probe_cont μ))
  rw [Side.potential,Side.potential]
  have h := site_chord M W ht hm hn
  rw [he] at h
  linarith only [h]

end Leaf
end Visibility
