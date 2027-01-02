module
public import Visibility.MarkCurvature
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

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


open scoped CompactlySupported

def WeakFamily (P : Measure X) (m : X → Law L) : Prop :=
  ∀ F : C(Msg L,ℝ), Integrable (fun i => Star.eval F (m i)) P

def WeakFamily.functional (h : WeakFamily P m) : C_c(Msg L,ℝ) →ₚ[ℝ] ℝ where
  toFun G := ∫ i, action (m i) G.toContinuousMap ∂P
  map_add' F G := by
    have he : (F+G).toContinuousMap = F.toContinuousMap+G.toContinuousMap := rfl
    simp only [he,map_add]
    exact integral_add (h _) (h _)
  map_smul' c F := by
    have he : (c • F).toContinuousMap = c • F.toContinuousMap := rfl
    simp only [he,map_smul]
    exact integral_smul _ _
  monotone' F G hfg := by
    apply integral_mono (h F.toContinuousMap) (h G.toContinuousMap)
    intro i
    exact integral_mono (compact_int F.toContinuousMap.continuous)
      (compact_int G.toContinuousMap.continuous) (fun u => hfg u)

theorem WeakFamily.probability (h : WeakFamily P m) :
    IsProbabilityMeasure (RealRMK.rieszMeasure h.functional) := by
  let F : C_c(Msg L,ℝ) := ⟨1,HasCompactSupport.of_compactSpace _⟩
  have he := RealRMK.integral_rieszMeasure h.functional F
  change (∫ _ : Msg L, (1:ℝ) ∂RealRMK.rieszMeasure h.functional) =
    ∫ i, (∫ _ : Msg L, (1:ℝ) ∂(m i).toMeasure) ∂P at he
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,measure_univ,ENNReal.toReal_one] at he
  exact isProbabilityMeasure_iff.mpr ((ENNReal.toReal_eq_one_iff _).mp he)

def WeakFamily.mean (h : WeakFamily P m) : Law L :=
  ⟨RealRMK.rieszMeasure h.functional,h.probability⟩

theorem WeakFamily.eval (h : WeakFamily P m) (F : C(Msg L,ℝ)) :
    Star.eval F h.mean = ∫ i, Star.eval F (m i) ∂P :=
  RealRMK.integral_rieszMeasure h.functional ⟨F,HasCompactSupport.of_compactSpace _⟩

theorem WeakFamily.prior (h : WeakFamily P m) (hm : ∀ i, M.HasPrior (m i)) :
    M.HasPrior h.mean := by
  intro a
  apply (h.eval (position a)).trans
  change (∫ i, (∫ u, u.val a ∂(m i).toMeasure) ∂P) = _
  simp only [hm _ a,integral_const,probReal_univ,one_smul]

end Ordered
end Visibility
