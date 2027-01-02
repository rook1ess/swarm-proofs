module
public import Visibility.ProductSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

variable {F : Children L (k+1) → ℝ} {J : Children L k → ℝ}


def interval : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance interval_probability : IsProbabilityMeasure interval := by
  rw [isProbabilityMeasure_iff,interval,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,Real.volume_Icc,sub_zero,ENNReal.ofReal_one]

theorem product_increment (hf : Continuous F) (hj : Continuous J) (hp : Pivot μ ν F J) :
    (∫ v, F v ∂draws ν (k+1)) - (∫ v, F v ∂draws μ (k+1)) =
      ((k+1:ℕ):ℝ)*(∫ s, (∫ v, J v ∂draws (chord μ ν s) k) ∂interval) := by
  have hc := (draws_cont hf).comp (chord_cont μ ν)
  have hd : Continuous (fun s =>
      ((k+1:ℕ):ℝ)*(∫ v, J v ∂draws (chord μ ν s) k)) :=
    continuous_const.mul ((draws_cont hj).comp (chord_cont μ ν))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun z hz => product_slope hf hj hp hz) (hd.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_const_mul] at he
  simpa only [Function.comp_apply,chord_start,chord_finish,interval] using he.symm

theorem poisson_increment {t : ℝ} (hf : Continuous F) (hj : Continuous J)
    (hp : Pivot μ ν F J) :
    pois t (k+1)*(∫ v, F v ∂draws ν (k+1)) - pois t (k+1)*(∫ v, F v ∂draws μ (k+1)) =
      t*(∫ s, pois t k*(∫ v, J v ∂draws (chord μ ν s) k) ∂interval) := by
  rw [← mul_sub,product_increment hf hj hp,integral_const_mul,← mul_assoc,
    mul_comm (pois t (k+1)),pois_next,mul_assoc]

theorem interval_sum {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ} (hc : ∀ k, Continuous (f k))
    (ha : Summable a) (hb : ∀ k s, ‖f k s‖ ≤ a k) :
    HasSum (fun k => ∫ s, f k s ∂interval) (∫ s, ∑' k, f k s ∂interval) := by
  have hi (k : ℕ) : Integrable (f k) interval :=
    Integrable.of_bound (hc k).aestronglyMeasurable (a k) (Eventually.of_forall (hb k))
  apply hasSum_integral_of_summable_integral_norm hi
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ ha
  intro k
  exact (integral_mono (hi k).norm (integrable_const (a k)) (hb k)).trans_eq (by simp)

end Leaf
end Visibility
