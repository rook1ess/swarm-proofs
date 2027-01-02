module
public import Visibility.RadiusContinuity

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


def clockDispersion (z : ℝ) (hd : 0 < d) (r : ℝ) :=
  observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
    (fun Q => radius (gap (emp Q) (clockLaw M W H n t z)) hd b r ^ 2) z

omit [Nonempty L] [DecidableEq L] in
theorem full_limit (hz : 0 ≤ z) {F : Eval (Labels n L)} (h : Limited F) :
    Tendsto (fun p => (augmented W H n z p).fullEval M t F) (𝓝[>] 0)
      (𝓝 (observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n F z)) := by
  apply (data_limit M (M.iid n) sm W H hu hz h).congr'
  filter_upwards with p
  rw [Side.full_append _ M sm hu]
  exact (Side.Iso.comm _ _).condition_eq _ _

omit [Nonempty L] in
theorem limited_scatter (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (μ : Law L) :
    Limited (fun Q : FiniteLaw (Labels n L) => radius (gap (emp Q) μ) hd b r ^ 2) := by
  refine ⟨(2*b)^2,sq_nonneg _,fun Q => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (radius_nonneg _ hd hb hr) (gap_cap hd hb hr _ _) _

omit [Nonempty L] in
theorem scatter_change (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (μ : Law L) :
    |graphDispersion M W t n hd b r - W.fullEval M (n := n) t
      (fun Q => radius (gap (emp Q) μ) hd b r ^ 2)| ≤
      4*b*radius (gap (averageLaw M W t n) μ) hd b r := by
  unfold graphDispersion Side.fullEval condition
  rw [← expect_sub]
  apply abs_expect_le
  intro y
  rw [← expect_sub]
  exact abs_expect_le _ fun _ => square_change hd hb hr _ _ _

omit [Nonempty L] in
theorem clock_dispersion_limit (hz : 0 ≤ z) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) :
    Tendsto (fun p => graphDispersion M (augmented W H n z p) t n hd b r)
      (𝓝[>] 0) (𝓝 (clockDispersion M W H sm hu z hd r)) := by
  let μ := clockLaw M W H n t z
  let F := fun Q : FiniteLaw (Labels n L) => radius (gap (emp Q) μ) hd b r ^ 2
  have hv := full_limit M W H sm hu hz (F := F) (limited_scatter hd hb hr.le μ)
  have he := (radius_weak hd hb hr (clock_law_limit M W H sm hu hz)).const_mul (4*b)
  rw [mul_zero] at he
  have hh : Tendsto (fun p => graphDispersion M (augmented W H n z p) t n hd b r -
      (augmented W H n z p).fullEval M t F) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm (fun _ => by
      rw [Real.norm_eq_abs];exact scatter_change _ _ hd hb hr.le _) he
  simpa only [sub_add_cancel,zero_add,clockDispersion] using hh.add hv

end ReplicaMetric
end Visibility
