module
public import Visibility.EntropyAction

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


theorem trace_nonneg {f : C(Msg L,ℝ)}
    (hn : ∀ s, ∀ w ∈ (trace M K x y s).toMeasure.support, 0 ≤ f w) :
    0 ≤ integralTest M K x y f := by
  apply integral_nonneg
  intro s
  apply integral_nonneg_of_ae
  filter_upwards [Measure.support_mem_ae (μ := (trace M K x y s).toMeasure)] with w hw
  exact hn s w hw

theorem local_endpoints (hc : Continuous K) (x y : M.Domain) {f : C(Msg L,ℝ)}
    (hn : ∀ s, ∀ w ∈ (trace M K x y s).toMeasure.support, 0 ≤ f w)
    (he : integralTest M K x y f = 0)
    {u : Msg L} (hu : u ∈ (K x).val.toMeasure.support ∨ u ∈ (K y).val.toMeasure.support) :
    f u = 0 := by
  let F : C(Msg L,ℝ) := ⟨fun w => max (f w) 0,f.continuous.max continuous_const⟩
  have hv (s) : Star.eval F (trace M K x y s) = Star.eval f (trace M K x y s) :=
    by
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ := (trace M K x y s).toMeasure)] with w hw
      exact max_eq_left (hn s w hw)
  have hF : integralTest M K x y F = 0 := by
    unfold integralTest
    simp_rw [hv]
    exact he
  have hh := trace_endpoints M hc x y (f := F) (fun w => le_max_right _ _) hF hu
  have hz : 0 ≤ f u := by
    rcases hu with hu|hu
    · apply hn 0
      rwa [trace,line_start]
    apply hn 1
    rwa [trace,line_finish]
  exact (max_eq_left hz).symm.trans hh

variable {c e : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hc : 0 < c) (hh : Box c e h)

include hh in
theorem Rule.read (hR : Rule M t K V) (x y : M.Domain) :
    readout (K y).val h-readout (K x).val h =
      t*integralTest M K x y (childDiff M x.val y.val (entropyTest hc h)) := by
  rw [← hR.child x y,gap,sub_apply,readout_apply hc hh,readout_apply hc hh]

include hd hw hh in
theorem ordered_children (hR : Rule M t K V) (ht : 0 < t) (ho : Below d b x.val y.val)
    (he : siteValue M t V x = siteValue M t V y)
    (s : ℝ) (w : Msg L) (hw' : w ∈ (trace M K x y s).toMeasure.support) :
    0 ≤ childDiff M x.val y.val (entropyTest hc h) w := by
  have hu : Slice M d b x y (onLine M x y s) := chord_order hd ho s
  have hw₀ : ∀ i j, M.kernel i j ∈ Set.Icc d b :=
    fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩
  apply entropy_diff_positive M hd hw hc hh x.property y.property ho
  exact slice_zero M hR ht hw₀ he ⟨.refl _,ho⟩ ⟨ho,.refl _⟩ ho ⟨_,hu,hw'⟩

end Leaf
end Visibility
