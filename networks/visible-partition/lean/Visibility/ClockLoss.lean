module
public import Visibility.ClockUpdate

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


def clockResidual (n : ℕ) [NeZero n] (ht : 0 ≤ t) (z : ℝ) :=
  gap (clockLaw M W H n t z) (clockBP M W H ht (clock_prior M W H n t z) z)

def clockLoss (ht : 0 < t) (z : ℝ) (hd : 0 < d) (r : ℝ) :=
  |clockSlope M W H n t z - M.H (clockLaw M W H n t z)| +
    (clockDispersion M W H sm hu z hd r + radius (clockResidual M W H n ht.le z) hd b r ^ 2)

variable (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

include sm hw in
omit [Nonempty L] in
theorem residual_limit (ht : 0 ≤ t) (hz : 0 ≤ z) (hb : d ≤ b) (hr : 1 < r) :
    Tendsto (fun p => radius (errorMap M (augmented W H n z p) ht
      (averageLaw M (augmented W H n z p) t n)) hd b r) (𝓝[>] 0)
        (𝓝 (radius (clockResidual M W H n ht z) hd b r)) := by
  let μ := clockLaw M W H n t z
  let S := fun p => augmented W H n z p
  have he := (radius_weak hd hb hr
    (clock_law_limit M W H sm (fun a i => (hw a i).2) hz)).const_mul (1+exp (t*2*b))
  rw [mul_zero] at he
  have hv := pulse_defect M W H ht (clock_prior M W H n t z) n hz hd hb hr
  have hh : Tendsto (fun p =>
      radius (errorMap M (S p) ht (averageLaw M (S p) t n)) hd b r -
      radius (errorMap M (S p) ht μ) hd b r) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm (fun p => by
      rw [Real.norm_eq_abs];exact error_distance M (S p) ht hd hb hr.le hw _ _) he
  simpa only [S,μ,clockResidual,sub_add_cancel,zero_add] using hh.add hv

include hw in
omit [Nonempty L] in
theorem loss_limit (ht : 0 < t) (hz : 0 ≤ z) (hb : d ≤ b) (hr : 1 < r) :
    Tendsto (fun p => graphLoss M (augmented W H n z p) ht n hd b r) (𝓝[>] 0)
      (𝓝 (clockLoss M W H sm hu ht z hd r)) := by
  have hv := M.H_cont.continuousAt.tendsto.comp (clock_law_limit M W H sm hu hz)
  have hg := ((clock_slope_limit M W H hd hw sm hz).sub hv).abs
  exact hg.add ((clock_dispersion_limit M W H sm hu hz hd hb hr).add
    ((residual_limit M W H sm hd hw ht.le hz hb hr).pow 2))

omit [Nonempty L] in
theorem score_from_mean (hz : 0 ≤ z) {J : Type*} [Fintype J] (V : Side L J) :
    observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n (MarkFlow.site V n).info z =
      V.average (clockLaw M W H n t z) := by
  change _ = Visibility.Star.eval (costTest V) _
  rw [clock_eval M W H sm hu hz,show (MarkFlow.site V n).info =
    fun Q => V.average (emp Q) from funext (site_info V)]
  rfl

include sm hu in
omit [Nonempty L] in
theorem mean_derivative (hz : 0 ≤ z) :
    HasDerivAt (priceGraph M W H n t) (H.average (clockLaw M W H n t z)) z := by
  rw [← score_from_mean M W H sm hu hz H]
  exact priceGraph_deriv M sm W H hu z

end ReplicaMetric
end Visibility
