module
public import Visibility.ChildGain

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

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [NeZero n] {O : Type*} [Fintype O] (S : Side L Y) (H : Side L Z)
    (U : Side L O) (hu : ∀ i j, M.kernel i j ≤ b) {z : ℝ}

open MeasureTheory DegreeTest
variable {s t : ℝ} (μ : Law X) (f : C(Msg X,ℝ))


def pulseTerms (k : ℕ) := Star.eval f ((program W V k).fuse μ)

theorem pulse_growth : Growth (pulseTerms W V μ f) ‖f‖ :=
  fun k => (ReplicaMetric.eval_absolute _ _).trans
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num)))

theorem pulse_read (z : ℝ) (u : Msg X) :
    pulseTest W V z f u = ∑' k, pois z k*(program W V k).test f u := by
  have hg : Growth (values (state u) W V (fun Q => f (report Q))) ‖f‖ := fun k =>
    (abs_expect_le _ fun _ => f.norm_coe_le_norm _).trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num)))
  simp_rw [state_test]
  exact (hg.has_sum z).tsum_eq.symm

theorem pulse_series (hz : 0 ≤ z) :
    HasSum (fun k => pois z k*pulseTerms W V μ f k) (Star.eval f (pulse W V μ z)) := by
  have hg := (pulse_growth W V μ f).has_sum z
  let F := fun k u => pois z k*(program W V k).test f u
  have hc (k) : Continuous (F k) := continuous_const.mul (Side.test_cont _ f.continuous)
  have hs := (pois_total z).summable.mul_right ‖f‖
  have hb (k u) : ‖F k u‖ ≤ pois z k*‖f‖ := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pois_nonneg hz _)]
    exact mul_le_mul_of_nonneg_left ((program W V k).test_max f u) (pois_nonneg hz _)
  rw [pulse_value W V μ hz f,funext (pulse_read W V f z),integral_series hc hs hb]
  have he (k) : ∫ u, F k u ∂μ.toMeasure = pois z k*pulseTerms W V μ f k := by
    rw [pulseTerms,Star.eval,Side.fuse_eval _ _ f.continuous]
    exact integral_const_mul _ _
  simp_rw [he]
  exact hg.summable.hasSum

theorem pulse_average (hz : 0 ≤ z) :
    Star.eval f (pulse W V μ z) = poissonAverage (pulseTerms W V μ f) z :=
  (pulse_series W V μ f hz).unique ((pulse_growth W V μ f).has_sum _)

end MarkFlow
end Visibility
