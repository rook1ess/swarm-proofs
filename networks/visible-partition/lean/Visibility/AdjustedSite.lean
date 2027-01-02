module
public import Visibility.SignalCost

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MeasureTheory MarkFlow Visibility.Star

def offset := M.prior.expect W.divergenceAt

def adjustedSite (t : ℝ) (μ : Law L) :=
  M.psi t μ + W.offset M-M.bpValue t μ W.signal

def adjustedPotential (t : ℝ) (μ : Law L) :=
  W.adjustedSite M t μ - t*M.H μ

omit [DecidableEq L] in
theorem prior_linear {μ : Law L} (hm : M.HasPrior μ) :
    ∫ u, linearTest W.divergenceAt u ∂μ.toMeasure = W.offset M := by
  rw [M.linear_mean hm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq L] in
theorem adjusted_exact (ht : 0 ≤ t) {μ : Law L} (hm : M.HasPrior μ) :
    W.adjustedSite M t μ = W.psi M t μ := by
  rw [adjustedSite,psi_decomp W M ht,M.bpValue_eq ht hm,M.bpValue_eq ht hm]
  have he : (∫ u, W.signal u ∂M.BP t μ) = W.offset M -
      ∫ u, W.cost u ∂M.BP t μ := by
    change (∫ u, linearTest W.divergenceAt u-W.cost u ∂(M.updateLaw ht hm).toMeasure) = _
    rw [integral_sub (compact_int (linear_cont _)) (compact_int W.cost_cont),
      W.prior_linear M (M.bp_prior ht hm)]
    rfl
  rw [he]
  change _ = M.psi t μ + ∫ u, W.cost u ∂M.BP t μ
  ring

omit [DecidableEq L] in
theorem potential_exact (ht : 0 ≤ t) {μ : Law L} (hm : M.HasPrior μ) :
    W.adjustedPotential M t μ = W.potential M t μ := by
  rw [adjustedPotential,W.adjusted_exact M ht hm,potential]

omit [DecidableEq L] [NeZero n] in
theorem root_linear (t : ℝ) (Q : FiniteLaw (Labels n L)) :
    (M.birth t Q).expect (fun y => linearTest W.divergenceAt (M.newRoot t Q y)) =
      W.offset M := by
  apply Eq.trans _ (M.prior.replica_marginal (M.fanGiven t Q) W.divergenceAt)
  exact expect_congr _ fun _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq L] [NeZero n] in
theorem root_signal (t : ℝ) (Q : FiniteLaw (Labels n L)) :
    M.rootTest t (costTest W) Q = W.offset M-M.rootTest t W.signal Q := by
  have he : M.rootTest t W.signal Q = (M.birth t Q).expect
      (fun y => linearTest W.divergenceAt (M.newRoot t Q y)-W.cost (M.newRoot t Q y)) := rfl
  rw [he,expect_sub,W.root_linear M t Q,sub_sub_cancel]
  rfl

theorem star_difference (t : ℝ) (Q : FiniteLaw (Labels n L)) :
    W.chargeStar M t Q - W.adjustedSite M t (emp Q) =
    (M.birthKL t Q-M.psi t (emp Q)) - (M.rootTest t W.signal Q-M.bpValue t (emp Q) W.signal) := by
  rw [chargeStar,W.root_signal,adjustedSite]
  ring

end Side
end Visibility
