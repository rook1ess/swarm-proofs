module
public import Visibility.MeanGap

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


include hb hr

theorem defect_positive (ht : 0 ≤ t) (x : M.Domain) (s : ℝ) :
    0 ≤ defect M W H ht hd b r x s :=
  radius_nonneg _ hd hb.le hr.le

include hw in
theorem defect_distance (ht : 0 ≤ t) (x y : M.Domain) (hs : 0 ≤ s) :
    |defect M W H ht hd b r x s - defect M W H ht hd b r y s| ≤
      (1+exp (t*2*b))*radius (gap x.val y.val) hd b r := by
  have le₁ := pulse_defect M W H ht x.property 1 hs hd hb.le hr
  have le₂ := pulse_defect M W H ht y.property 1 hs hd hb.le hr
  exact le_of_tendsto (le₁.sub le₂).abs (Eventually.of_forall fun p =>
    error_distance M (augmented W H 1 s p) ht hd hb.le hr.le hw _ _)

theorem pulse_distance (μ : Law L) (hs : s ∈ Set.Icc 0 U) (hz : z ∈ Set.Icc 0 U) :
    radius (gap (pulse W H μ z) (pulse W H μ s)) hd b r ≤ 3*exp U*b*|z-s| := by
  rcases le_total s z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact pulse_movement W H hd hb hr μ hs.1 h hz.2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),radius_symm hd hb.le hr.le]
  exact pulse_movement W H hd hb hr μ hz.1 h hs.2

theorem defect_shift (ht : 0 ≤ t) (x : M.Domain)
    (hs : s ∈ Set.Icc 0 U) (hz : z ∈ Set.Icc 0 U) :
    defect M W H ht hd b r x s ≤ defect M W H ht hd b r x z + 3*exp U*b*|z-s| := by
  apply (triangular hd hb hr x.val (clockBP M W H ht x.property z)
    (clockBP M W H ht x.property s)).trans
  exact add_le_add le_rfl (pulse_distance W H hd hb hr _ hs hz)

include hw in
theorem defect_transport (ht : 0 ≤ t) (ht' : t ≤ T) (x y : M.Domain)
    (hs : s ∈ Set.Icc 0 U) (hz : z ∈ Set.Icc 0 U) :
    defect M W H ht hd b r x s ≤ defect M W H ht hd b r y z +
      3*exp U*b*|z-s| + (1+exp (T*2*b))*radius (gap y.val x.val) hd b r := by
  have hp := hd.trans hb
  have he := (le_abs_self _).trans (defect_distance M W H hd hb hr hw ht x y hs.1)
  rw [radius_symm hd hb.le hr.le] at he
  apply (sub_le_iff_le_add'.mp he).trans
  apply add_le_add (defect_shift M W H hd hb hr ht y hs hz)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' two_pos.le) hp.le)))
    (radius_nonneg _ hd hb.le hr.le)

end Ordered
end Visibility
