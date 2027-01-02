module
public import Visibility.PulseLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) {z : ℝ}


variable {μ ν : Law L} (ht : 0 ≤ t)

def clockBP (hm : M.HasPrior μ) (z : ℝ) :=
  pulse W H (M.updateLaw ht hm) z

omit [Nonempty L] [DecidableEq L] in
theorem clock_bp_prior (hm : M.HasPrior μ) (z : ℝ) :
    M.HasPrior (clockBP M W H ht hm z) :=
  pulse_prior W H (M.bp_prior ht hm) z

omit [Nonempty L] [DecidableEq L] in
theorem clock_bp_initial (hm : M.HasPrior μ) :
    clockBP M W H ht hm 0 = W.update M ht hm :=
  pulse_zero _ _ _

omit [Nonempty L] [DecidableEq L] in
theorem clock_bp_limit (hm : M.HasPrior μ) (n : ℕ) [NeZero n] (hz : 0 ≤ z) :
    Tendsto (fun p => (augmented W H n z p).update M ht hm)
      (𝓝[>] 0) (𝓝 (clockBP M W H ht hm z)) :=
  pulse_limit W H (M.updateLaw ht hm) n hz

omit [Nonempty L] [DecidableEq L] in
theorem error_gap (hm : M.HasPrior μ) :
    errorMap M W ht μ = gap μ (W.update M ht hm) := by
  ext f
  rw [error_eval,Side.discrepancy,Side.prediction,M.bpValue_eq ht hm,
    gap_eval,Side.update,Side.fuse_eval _ _ f.continuous]
  rfl

omit [Nonempty L] [DecidableEq L] in
theorem error_difference (μ ν : Law L) :
    errorMap M W ht μ-errorMap M W ht ν = gap μ ν-response M W ht μ ν := by
  unfold gap response update
  abel

omit [Nonempty L] [DecidableEq L] in
theorem error_distance (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (μ ν : Law L) :
    |radius (errorMap M W ht μ) hd b r-radius (errorMap M W ht ν) hd b r| ≤
      (1+exp (t*2*b))*radius (gap μ ν) hd b r := by
  apply (radius_change hd hb hr _ _).trans
  rw [error_difference,add_mul,one_mul]
  exact (radius_sub hd hb hr _ _).trans (add_le_add le_rfl (update_lip M W hd hb hr hw ht _ _))

omit [Nonempty L] [DecidableEq L] in
theorem pulse_defect (hm : M.HasPrior μ) (n : ℕ) [NeZero n] (hz : 0 ≤ z)
    (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) :
    Tendsto (fun p => radius (errorMap M (augmented W H n z p) ht μ) hd b r)
      (𝓝[>] 0) (𝓝 (radius (gap μ (clockBP M W H ht hm z)) hd b r)) := by
  simp_rw [error_gap _ _ _ hm]
  apply radius_tendsto hd hb hr (fun _ => gap_norm _ _)
  intro f
  exact (((eval_cont f).continuousAt.tendsto.comp
    (clock_bp_limit M W H ht hm n hz)).const_sub (Visibility.Star.eval f μ))

end ReplicaMetric
end Visibility
