module
public import Visibility.MeasurableFamily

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


abbrev fieldSpace (U : ℝ) := M.Domain × Set.Icc (0:ℝ) U

def samplePoint (x : X → M.Domain) (hq : ∀ i, q i ∈ Set.Icc 0 U) (i : X) :
    fieldSpace M U := (x i,⟨q i,hq i⟩)

def rising [LE X] (x : X → M.Domain) := ∀ i j, i ≤ j → Astra.Refines (x i).val (x j).val

section
variable [TopologicalSpace X] [OpensMeasurableSpace X] [LinearOrder X] [OrderClosedTopology X]

theorem ordered_separates (hx : rising M x) (hm : Monotone q) (hq : ∀ i, q i ∈ Set.Icc 0 U) :
    (observable (samplePoint M x hq)).SeparatesPoints := by
  let A := observable (samplePoint M x hq)
  intro a b hab
  by_contra h
  have he (G : C(fieldSpace M U,ℝ)) (hG : G ∈ A) : G a = G b :=
    by_contra fun hg => h ⟨G,⟨G,hG,rfl⟩,hg⟩
  let t : C(fieldSpace M U,ℝ) :=
    ⟨fun p => p.2.val,continuous_subtype_val.comp continuous_snd⟩
  have ht : t ∈ A := hm.measurable
  have hz : a.2 = b.2 := Subtype.ext (he t ht)
  have hv (f : Msg L → ℝ) (hf : Supported f) :
      (∫ u, f u ∂a.1.val.toMeasure) = ∫ u, f u ∂b.1.val.toMeasure := by
    let G : C(fieldSpace M U,ℝ) := ⟨fun p => ∫ u, f u ∂p.1.val.toMeasure,
      (law_cont hf.1).comp (continuous_subtype_val.comp continuous_fst)⟩
    have hG : Monotone (fun i => G (samplePoint M x hq i)) := fun i j hij => hx i j hij f hf
    exact he G hG.measurable
  have h₁ : Astra.Refines a.1.val b.1.val := fun f hf => (hv f hf).le
  have h₂ : Astra.Refines b.1.val a.1.val := fun f hf => (hv f hf).ge
  exact hab (Prod.ext (Subtype.ext (h₁.antisymm h₂)) hz)

theorem ordered_integrable (P : Measure X) [IsProbabilityMeasure P]
    (hx : rising M x) (hm : Monotone q) (hq : ∀ i, q i ∈ Set.Icc 0 U)
    {F : fieldSpace M U → ℝ} (hc : Continuous F) :
    Integrable (fun i => F (samplePoint M x hq i)) P :=
  observable_integrable (ordered_separates M hx hm hq) F hc

theorem rising_weak (P : Measure X) [IsProbabilityMeasure P] (hx : rising M x) :
    WeakFamily P (fun i => (x i).val) := by
  intro f
  exact ordered_integrable M P hx (show Monotone (fun _ : X => (0:ℝ)) from monotone_const)
    (U := 0) (fun _ => ⟨le_rfl,le_rfl⟩)
    (F := fun p => Star.eval f p.1.val)
    ((eval_cont f).comp (continuous_subtype_val.comp continuous_fst))

theorem rising_energy (P : Measure X) [IsProbabilityMeasure P] (hx : rising M x) :
    Integrable (fun i => M.H (x i).val) P :=
  ordered_integrable M P hx (show Monotone (fun _ : X => (0:ℝ)) from monotone_const) (U := 0) (fun _ => ⟨le_rfl,le_rfl⟩)
    (F := fun p => M.H p.1.val) (M.H_cont.comp (continuous_subtype_val.comp continuous_fst))

end

end Ordered
end Visibility
