module
public import Visibility.SmoothingBudget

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

def residualSquare (ht : 0 ≤ t) (hd : 0 < d) (b r : ℝ)
    (x : X → M.Domain) (q : X → ℝ) (i : X) := defect M W H ht hd b r (x i) (q i) ^ 2

def combinedLoss (ht : 0 ≤ t) (hd : 0 < d) (b r : ℝ)
    (x : X → M.Domain) (q : X → ℝ) (p : WeakFamily P (fun i => (x i).val)) :=
  dispersion p hd b r + secondSpread P q + secondSpread P (fun i => H.average (x i).val) +
    defect M W H ht hd b r (posteriorMean M p) (∫ i, q i ∂P) ^ 2

variable [Nonempty L] [DecidableEq L]

include hb hr hw in
theorem ordered_smoothing (hR : Rich M) (hp : tailRate d b r < 1) (hH : reveals H)
    (T U : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {I : Type w} [MeasurableSpace I] {P : Measure I} [IsProbabilityMeasure P]
      (x : I → M.Domain) (q : I → ℝ) (p : WeakFamily P (fun i => (x i).val)),
    (∀ i, q i ∈ Set.Icc 0 U) →
    (∀ i j, orderedAt (q i) (q j) (x i).val (x j).val) →
    Integrable q P → Integrable (fun i => M.H (x i).val) P →
    Integrable (residualSquare M W H ht hd b r x q) P →
    0 ≤ jensenGap M p ∧ combinedLoss M W H ht hd b r x q p ≤
      K*(jensenGap M p + ∫ i, residualSquare M W H ht hd b r x q i ∂P) := by
  obtain ⟨K,hK,h⟩ := two_samples.{v} M H hd hb hr hw hR hp hH T U hc
  have hst := stability_pos b T U
  refine ⟨36*K+stability b T U*(1+12*K),by positivity,?_⟩
  intro Y _ W hW t ht ht' I _ P _ x q p hu ho hq hi ha
  have hg := jensen_nonneg M p hi ho
  refine ⟨hg,?_⟩
  let a := residualSquare M W H ht hd b r x q
  let B := smoothingCost M p K a
  have hp' := smoothing_point M H hd hb hr p hi ha hq
    (K := K) (fun i j => h W hW t ht ht' (x i) (x j) (q i) (q j) (hu i) (hu j) (ho i j))
  have hi' : Integrable B P := smoothing_integrable M p hi K ha
  have hv := average_budget H hd p hi' hp'
  have hz := integral_range hq hu
  have he (i : I) : defect M W H ht hd b r (posteriorMean M p) (∫ j, q j ∂P) ^ 2 ≤
      stability b T U*(a i+B i) :=
    (defect_square M W H hd hb hr hw ht ht' _ (x i) hz (hu i)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hp' i)) hst.le)
  exact total_budget hg hst.le (smoothing_mean M p hi K ha) hv (constant_budget ha hi' he)

end Ordered
end Visibility
