module
public import Visibility.DefectContinuity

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


variable [TopologicalSpace X] [OpensMeasurableSpace X] [LinearOrder X] [OrderClosedTopology X]

omit [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [OrderClosedTopology X] in
theorem rising_pair (hx : rising M x) (hm : Monotone q) (i j : X) :
    orderedAt (q i) (q j) (x i).val (x j).val := by
  rcases le_total i j with h|h
  · exact Or.inl ⟨hm h,hx i j h⟩
  exact Or.inr ⟨hm h,hx j i h⟩

theorem rising_mark (P : Measure X) [IsProbabilityMeasure P] (hx : rising M x) (c : ℝ) :
    Integrable (fun i => (H.average (x i).val-c)^2) P :=
  ordered_integrable M P hx (show Monotone (fun _ : X => (0:ℝ)) from monotone_const)
    (U := 0) (fun _ => ⟨le_rfl,le_rfl⟩)
    (F := fun p => (H.average p.1.val-c)^2)
    ((((eval_cont (costTest H)).comp (continuous_subtype_val.comp continuous_fst)).sub
      continuous_const).pow 2)

include hb hr in
theorem rising_dispersion (P : Measure X) [IsProbabilityMeasure P] (hx : rising M x)
    (ν : Law L) :
    Integrable (fun i => radius (gap (x i).val ν) hd b r ^ 2) P := by
  apply ordered_integrable M P hx (show Monotone (fun _ : X => (0:ℝ)) from monotone_const)
    (U := 0) (fun _ => ⟨le_rfl,le_rfl⟩) (F := fun p => radius (gap p.1.val ν) hd b r ^ 2)
  apply Continuous.pow
  apply continuous_iff_continuousAt.mpr
  intro p
  apply radius_tendsto hd hb.le hr (fun _ => gap_norm _ _)
  intro F
  have he : Continuous (fun y : fieldSpace M 0 => Star.eval F y.1.val) :=
    (eval_cont F).comp (continuous_subtype_val.comp continuous_fst)
  exact he.continuousAt.tendsto.sub_const (Star.eval F ν)

theorem bounded_moment {A : ℝ} (P : Measure X) [IsProbabilityMeasure P]
    (hm : Monotone q) (hb : ∀ i, |q i| ≤ A) :
    Integrable q P ∧ ∀ c : ℝ, Integrable (fun i => (q i-c)^2) P := by
  refine ⟨Integrable.of_bound hm.measurable.aestronglyMeasurable A
    (Eventually.of_forall fun i => by rw [Real.norm_eq_abs];exact hb i),?_⟩
  intro c
  apply Integrable.of_bound ((hm.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable
    ((A+|c|)^2)
  apply Eventually.of_forall
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hb i) le_rfl)) _

end Ordered
end Visibility
