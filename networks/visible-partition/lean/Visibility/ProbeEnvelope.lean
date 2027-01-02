module
public import Visibility.CommonProbes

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

variable {I : Type*} [Fintype I] (R : I → Side L Bool) {s z : ℝ}
    (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)


def envelope :=
  √((1+MarkFlow.scale L^2*(n*W.meanDependence M t n))/n) +
    (1+(Fintype.card I:ℝ)) * ∑ i, markVariance M W (boost (family R i)) sm hu

def envelopeLimit (z : ℝ) :=
  let G := baseData M W sm hu
  let A := MarkFlow.site (simultaneous R) n
  √((1+MarkFlow.scale L^2*(n*observed (M.iid n) G A n Side.burden z))/n) +
    (1+(Fintype.card I:ℝ)) *
      ∑ i, mixedVariance (M.iid n) G A (MarkFlow.site (boost (family R i)) n) n z

theorem envelope_bound :
    √((1+kappa M W t n)/n) + probeSum M W R sm hu ≤ envelope M W R sm hu := by
  refine add_le_add (sqrt_le_sqrt (div_le_div_of_nonneg_right
    (add_le_add le_rfl ?_) (Nat.cast_nonneg _))) (total_variance_bound M W R sm hu)
  rw [kappa_eq M W sm hu]
  exact (curvature_at_origin M W sm hu).2

theorem envelope_limit (hz : 0 ≤ z) :
    Tendsto (fun p => envelope M (augmented W (simultaneous R) n z p) R sm hu)
      (𝓝[>] 0) (𝓝 (envelopeLimit M W R sm hu z)) := by
  have hd := dependence_limit M sm W (simultaneous R) hu hz
  have hv := tendsto_finsetSum Finset.univ (fun i _ =>
    variance_limit M (M.iid n) sm W (simultaneous R) (boost (family R i)) hu hz)
  exact (((((hd.const_mul (n:ℝ)).const_mul (MarkFlow.scale L^2)).const_add 1).div_const (n:ℝ)).sqrt).add
    (hv.const_mul (1+(Fintype.card I:ℝ)))

theorem scale_sqrt {x y a c m : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hy : 0 ≤ y) (hxy : x ≤ c*y) :
    √((1+a*x)/m) ≤ √(1+a*c)*√((1+y)/m) := by
  rw [← Real.sqrt_mul (by positivity),← mul_div_assoc]
  apply sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ hm
  linarith only [mul_le_mul_of_nonneg_left hxy ha,hy,mul_nonneg ha hc]

def clockError {X J : Type*} [Fintype X] [Fintype J]
    (P : FiniteLaw X) {O : Type*} [Fintype O] (G : Side X O) (A : Side X J)
    (m z s : ℝ) :=
  √((1+curvature P G A m z)/m) + windowRate m s (MarkFlow.width P A G m z s)

theorem clockError_nonneg {X J : Type*} [Fintype X] [Fintype J]
    (P : FiniteLaw X) {O : Type*} [Fintype O] (G : Side X O) (A : Side X J)
    {m : ℝ} (hm : 0 ≤ m) (hs : 0 < s) (hz : s ≤ z) :
    0 ≤ clockError P G A m z s :=
  add_nonneg (sqrt_nonneg _) (rate_nonneg P A G hm hs hz)

end ReplicaMetric
end Visibility
