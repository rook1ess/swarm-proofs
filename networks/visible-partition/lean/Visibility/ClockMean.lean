module
public import Visibility.ClockDensity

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


def clockLaw (n : ℕ) [NeZero n] (t z : ℝ) :=
  ((Ultrafilter.of (𝓝[>] (0:ℝ))).map fun p =>
    averageLaw M (augmented W H n z p) t n).lim

omit [Nonempty L] in
theorem mean_tends (n : ℕ) [NeZero n] (t z : ℝ) :
    Tendsto (fun p => averageLaw M (augmented W H n z p) t n)
      (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ) (𝓝 (clockLaw M W H n t z)) :=
  (Ultrafilter.map _ _).le_nhds_lim

omit [Nonempty L] in
theorem clock_prior (n : ℕ) [NeZero n] (t z : ℝ) : M.HasPrior (clockLaw M W H n t z) :=
  M.prior_closed.mem_of_tendsto (mean_tends M W H n t z)
    (Eventually.of_forall fun _ => average_prior _ _ _ _)

omit [Nonempty L] [DecidableEq L] in
theorem eval_absolute (f : C(Msg L,ℝ)) (μ : Law L) :
    |Visibility.Star.eval f μ| ≤ ‖f‖ := by
  simpa only [Visibility.Star.eval,probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
      (f := fun u => f u) (Eventually.of_forall (fun u => f.norm_coe_le_norm u))

omit [Nonempty L] in
theorem test_mean (f : C(Msg L,ℝ)) :
    Visibility.Star.eval f (averageLaw M W t n) =
      condition (baseData M W sm hu).kernel (fun Q => Visibility.Star.eval f (emp Q)) (M.iid n) := by
  rw [Visibility.Star.eval,averageLaw,population,pooled_eval _ _ f.continuous]
  exact (Side.Iso.comm (W.column n) (M.network sm hu)).condition_eq (M.iid n)
    (fun Q => Visibility.Star.eval f (emp Q))

omit [Nonempty L] in
theorem mean_value (hz : 0 ≤ z) (f : C(Msg L,ℝ)) :
    Tendsto (fun p => Visibility.Star.eval f (averageLaw M (augmented W H n z p) t n))
      (𝓝[>] 0) (𝓝 (observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
        (fun Q => Visibility.Star.eval f (emp Q)) z)) := by
  apply (data_limit M (M.iid n) sm W H hu hz
    (G := fun Q => Visibility.Star.eval f (emp Q))
    ⟨_,norm_nonneg f,fun _ => eval_absolute _ _⟩).congr'
  exact Eventually.of_forall fun _ => (test_mean M _ sm hu f).symm

omit [Nonempty L] in
theorem clock_eval (hz : 0 ≤ z) (f : C(Msg L,ℝ)) :
    Visibility.Star.eval f (clockLaw M W H n t z) =
      observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
        (fun Q => Visibility.Star.eval f (emp Q)) z :=
  tendsto_nhds_unique ((eval_cont f).continuousAt.tendsto.comp (mean_tends M W H n t z))
    ((mean_value M W H sm hu hz f).mono_left (Ultrafilter.of_le _))

include sm hu in
omit [Nonempty L] in
theorem clock_law_limit (hz : 0 ≤ z) :
    Tendsto (fun p => averageLaw M (augmented W H n z p) t n)
      (𝓝[>] 0) (𝓝 (clockLaw M W H n t z)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F : C(Msg L,ℝ) := ⟨f,f.continuous⟩
  have he := mean_value M W H sm hu hz F
  rw [← clock_eval M W H sm hu hz F] at he
  exact he

end ReplicaMetric
end Visibility
