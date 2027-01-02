module
public import Visibility.ClosedRegion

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

variable {c e : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hR : Rule M t K V) (ht : 0 < t) (ho : Below d b x.val y.val)
    (he : siteValue M t V x = siteValue M t V y)


include ho

theorem carrier_left (hx : K x = x) :
    x.val.toMeasure.support ⊆ carrier M d b K x y :=
  fun _ hw' => subset_closure (show _ ∈ Region M d b K x y from
    ⟨x,⟨Below.refl _,ho⟩,by rwa [hx]⟩)

theorem carrier_right (hy : K y = y) :
    y.val.toMeasure.support ⊆ carrier M d b K x y :=
  fun _ hw' => subset_closure (show _ ∈ Region M d b K x y from
    ⟨y,⟨ho,Below.refl _⟩,by rwa [hy]⟩)

include hd in
theorem carrier_trace (s : ℝ) :
    (trace M K x y s).toMeasure.support ⊆ carrier M d b K x y :=
  fun _ hu => subset_closure (show _ ∈ Region M d b K x y from
    ⟨onLine M x y s,chord_order hd ho s,hu⟩)

include hd in
theorem carrier_mean (hc : Continuous K) :
    (meanLaw M hc x y).toMeasure.support ⊆ carrier M d b K x y := by
  let A := carrier M d b K x y
  let f : C(Msg L,ℝ) := ⟨fun u => Metric.infDist u A,Metric.continuous_infDist_pt _⟩
  have hn : A.Nonempty := by
    apply Set.Nonempty.mono (carrier_trace M (K := K) hd ho 0)
    exact Measure.nonempty_support (by
      intro he'
      have h := measure_univ (μ := (trace M K x y 0).toMeasure)
      simp [he'] at h)
  have he (s : ℝ) : Star.eval f (trace M K x y s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := (trace M K x y s).toMeasure)] with u hu
    exact Metric.infDist_zero_of_mem (carrier_trace M hd ho s hu)
  have he' : Star.eval f (meanLaw M hc x y) = 0 := by
    rw [mean_law_eval,integralTest]
    simp only [he,integral_zero]
  intro u hu
  have hz : f u = 0 := zero_on_support f.continuous (fun _ => Metric.infDist_nonneg) he' hu
  have hc' : IsClosed A := isClosed_closure
  have hmem := (Metric.mem_closure_iff_infDist_zero hn).mpr hz
  rw [hc'.closure_eq] at hmem
  exact hmem

end Leaf
end Visibility
