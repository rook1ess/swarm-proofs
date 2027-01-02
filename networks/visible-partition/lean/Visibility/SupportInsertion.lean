module
public import Visibility.BridgeLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}

variable {d b : ℝ} {D : Law L} {h : L → ℝ}


def distanceTest (μ : Law L) : C(Msg L,ℝ) :=
  ⟨fun u => Metric.infDist u μ.toMeasure.support,Metric.continuous_infDist_pt _⟩

theorem distance_zero (μ : Law L) : Star.eval (distanceTest μ) μ = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with w hw
  exact Metric.infDist_zero_of_mem hw

theorem distance_support (μ : Law L) {w : Msg L} (hz : distanceTest μ w = 0) :
    w ∈ μ.toMeasure.support := by
  have hs : μ.toMeasure.support.Nonempty := Measure.nonempty_support (by
    intro he
    have h := measure_univ (μ := μ.toMeasure)
    simp [he] at h)
  rw [← Measure.isClosed_support.closure_eq]
  exact (Metric.mem_closure_iff_infDist_zero hs).mpr hz

theorem Bridge.insert (hB : Bridge M t b K) (ht : 0 < t) {w v : Msg L}
    (hw : w ∈ (K x).val.toMeasure.support) (hv : v ∈ y.val.toMeasure.support) :
    attach M w v ∈ (K (onLine M x y (1/2))).val.toMeasure.support := by
  let ν := (K (onLine M x y (1/2))).val
  let f := distanceTest ν
  have hp : ∀ u, 0 ≤ f u := fun _ => Metric.infDist_nonneg
  have he := hB.zero M ht (x := x) (y := y) hp (distance_zero ν)
  have hz : extra M y.val f w = 0 :=
    zero_on_support (extra M y.val f).continuous (extra_nonneg M _ hp) he hw
  have hg : M.link w v * f (attach M w v) = 0 :=
    zero_on_support ((childAction M f).curry w).continuous
      (fun u => mul_nonneg (M.link_pos w u).le (hp _)) hz hv
  exact distance_support ν ((mul_eq_zero.mp hg).resolve_left (M.link_pos w v).ne')

theorem Slice.half {u v : M.Domain} (hd : 0 < d) (hu : Slice M d b x y u)
    (hv : Slice M d b x y v) : Slice M d b x y (onLine M u v (1/2)) := by
  have he (h : L → ℝ) (hh : Box d b h) :
      readout (onLine M u v (1/2)).val h =
        (1-1/2)*readout u.val h+(1/2)*readout v.val h := by
    rw [onLine,Subtype.coe_mk,chord_readout u.val v.val _ hd hh,
      clip_eq (by norm_num) (by norm_num)]
  constructor
  · intro a ha
    rw [he a ha]
    linarith only [hu.1 a ha,hv.1 a ha]
  intro a ha
  rw [he a ha]
  linarith only [hu.2 a ha,hv.2 a ha]

end Leaf
end Visibility
