module
public import Visibility.CenterCorrection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)

open Visibility.Star
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {m : X → Law L}


universe v w
variable [Nonempty L] [DecidableEq L]

include hb hr hw in
/-- Ordered smoothing over a bounded scalar parameter. No continuity of the
posterior path and no centering of the scalar distribution are required. -/
theorem smoothing (hR : Rich M) (hp : tailRate d b r < 1) (hH : reveals H)
    (T U : ℝ) (hc : 0 < C) {v₀ D : ℝ} (hv : 0 < v₀) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {I : Type w} [MeasurableSpace I] [TopologicalSpace I] [OpensMeasurableSpace I]
      [LinearOrder I] [OrderClosedTopology I] (P : Measure I) [IsProbabilityMeasure P]
      (x : I → M.Domain) (q : I → ℝ) (hx : rising M x), Monotone q →
    (∃ A : ℝ, ∀ i, |q i| ≤ A) → (∫ i, (q i)^2 ∂P) ≤ D → v₀ ≤ secondSpread P q →
    ∀ a h : ℝ, 0 ≤ h → a ∈ Set.Icc 0 U → (∀ i, level a h q i ∈ Set.Icc 0 U) →
      let p := rising_weak M P hx
      0 ≤ jensenGap M p ∧ smoothLoss M W H ht hd b r x q p a h ≤
        K*(jensenGap M p + ∫ i, residualSquare M W H ht hd b r x (level a h q) i ∂P) := by
  obtain ⟨K,hK,h⟩ := ordered_smoothing.{v,w} M H hd hb hr hw hR hp hH T U hc
  have hk := width_positive hv hD (3*exp U*b)
  refine ⟨widthCost v₀ D (3*exp U*b)*K,mul_pos hk hK,?_⟩
  intro Y _ W hW t ht ht' I _ _ _ _ _ P _ x q hx hm hbq hdq hv' a w hw' ha hu p
  obtain ⟨B,hB⟩ := hbq
  obtain ⟨hi,hi'⟩ := bounded_moment P hm hB
  have hj : Integrable (fun i => (q i)^2) P := by simpa only [sub_zero] using hi' 0
  have he := (mean_square hi hj (fun _ => le_rfl)).trans hdq
  have hq : Monotone (level a w q) := fun _ _ hij =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm hij) hw')
  have h₁ := h W hW t ht ht' x (level a w q) p hu (rising_pair M hx hq)
    (level_integrable hi a w) (rising_energy M P hx)
    (rising_residual M W H hd hb hr hw P ht hx hq hu)
  refine ⟨h₁.1,?_⟩
  rw [mul_assoc]
  exact (center_correction M W H hd hb hr p ht hi hv hv' he ha hu).trans
    (mul_le_mul_of_nonneg_left h₁.2 hk.le)

end Ordered
end Visibility
