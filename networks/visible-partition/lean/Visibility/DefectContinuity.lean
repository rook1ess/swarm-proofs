module
public import Visibility.OrderedFamily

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

variable {x : X → M.Domain} {q : X → ℝ}


include hb hr hw

theorem defect_absolute (ht : 0 ≤ t) (a b' : fieldSpace M U) :
    |defect M W H ht hd b r b'.1 b'.2.val - defect M W H ht hd b r a.1 a.2.val| ≤
      3*exp U*b*|b'.2.val-a.2.val| +
        (1+exp (t*2*b))*radius (gap b'.1.val a.1.val) hd b r := by
  have h₁ := defect_transport M W H hd hb hr hw ht le_rfl b'.1 a.1 b'.2.property a.2.property
  have h₂ := defect_transport M W H hd hb hr hw ht le_rfl a.1 b'.1 a.2.property b'.2.property
  rw [abs_sub_comm,radius_symm hd hb.le hr.le] at h₁
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem defect_continuous (ht : 0 ≤ t) (U : ℝ) :
    Continuous (fun p : fieldSpace M U => defect M W H ht hd b r p.1 p.2.val) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hl : Tendsto (fun p : fieldSpace M U => p.1.val) (𝓝 a) (𝓝 a.1.val) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have ht' : Tendsto (fun p : fieldSpace M U => p.2.val) (𝓝 a) (𝓝 a.2.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have h := (((ht'.sub_const a.2.val).abs).const_mul (3*exp U*b)).add
    ((radius_weak hd hb.le hr hl).const_mul (1+exp (t*2*b)))
  rw [sub_self,abs_zero,mul_zero,mul_zero,add_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro p
  rw [Real.norm_eq_abs]
  exact defect_absolute M W H hd hb hr hw ht a p

variable [TopologicalSpace X] [OpensMeasurableSpace X] [LinearOrder X] [OrderClosedTopology X]

theorem rising_residual (P : Measure X) [IsProbabilityMeasure P] (ht : 0 ≤ t)
    (hx : rising M x) (hm : Monotone q) (hq : ∀ i, q i ∈ Set.Icc 0 U) :
    Integrable (residualSquare M W H ht hd b r x q) P :=
  ordered_integrable M P hx hm hq ((defect_continuous M W H hd hb hr hw ht U).pow 2)

end Ordered
end Visibility
