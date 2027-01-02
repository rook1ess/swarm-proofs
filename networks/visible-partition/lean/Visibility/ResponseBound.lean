module
public import Visibility.CornerCancellation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b t ρ : ℝ} {r a : Msg L} {χ ζ : Law L}


theorem integral_absolute {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ᵐ x ∂P, |f x| ≤ g x) :
    |∫ x, f x ∂P| ≤ ∫ x, g x ∂P := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm f).trans
  apply integral_mono_ae (compact_int hf.norm) (compact_int hg)
  filter_upwards [hle] with x hx
  simpa only [Real.norm_eq_abs] using hx

def penalty (μ : Law L) (r a : Msg L) (w : Children L k) :=
  ∫ v, loss M w r v a ∂μ.toMeasure

theorem penalty_cont (μ : Law L) (r a : Msg L) :
    Continuous (penalty M μ r a (k := k)) := by
  have hc : Continuous (Function.uncurry fun (w : Children L k) (v : Msg L) =>
      loss M w r v a) := loss_cont M continuous_fst continuous_const continuous_snd continuous_const
  have h := continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hc isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

theorem charge_bound (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (hρ : 0 < ρ) (hr : ∀ i, ρ ≤ r.val i) (μ : Law L) (u a : Msg L) (w : Children L k) :
    |∫ v, remainder M w u a v ∂μ.toMeasure| ≤
      cubicConstant d b ρ * (1-d/b)^k * penalty M μ r a w := by
  rw [penalty,← integral_const_mul]
  apply integral_absolute (remainder M w u a).continuous
    (continuous_const.mul (loss_cont M continuous_const continuous_const continuous_id continuous_const))
  exact Eventually.of_forall fun v => by
    rw [remainder_eval]
    exact path_remainder M hd hw hρ hr w v a u

theorem response_bound (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (hρ : 0 < ρ) (hr : ∀ i, ρ ≤ r.val i)
    (he : gap ν μ (remainder M w u a) = -(2 * response M μ ν u a w)) :
    |response M μ ν u a w| ≤ cubicConstant d b ρ * (1-d/b)^k *
      (penalty M ν r a w + penalty M μ r a w) := by
  rw [mul_add]
  apply le_trans _ (add_le_add (charge_bound M hd hw hρ hr ν u a w)
    (charge_bound M hd hw hρ hr μ u a w))
  apply le_trans _ (abs_sub _ _)
  rw [← gap_eval,he,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)

end Walk
end Visibility
