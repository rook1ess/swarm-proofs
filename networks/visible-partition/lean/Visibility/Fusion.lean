module
public import Visibility.Side

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace Side
variable {L Y : Type*} [Fintype L] [Fintype Y] (W : Side L Y)

def component (μ : Law L) (y : Y) :=
  (μ.toMeasure.withDensity (fun u => ENNReal.ofReal (W.weight y u))).map (W.posterior y)

theorem component_mass (μ : Law L) (y : Y) :
    W.component μ y Set.univ = ENNReal.ofReal (∫ u, W.weight y u ∂μ.toMeasure) := by
  rw [component,Measure.map_apply (W.post_cont y).measurable MeasurableSet.univ,
    Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (compact_int (W.weight_cont y))
      (Eventually.of_forall fun u => (W.weight_pos _ u).le)]

theorem component_eval (μ : Law L) (y : Y) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ v, f v ∂W.component μ y =
      ∫ u, W.weight y u * f (W.posterior y u) ∂μ.toMeasure := by
  rw [component,integral_map (W.post_cont y).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (W.weight_cont y).measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (W.weight_pos _ _).le,smul_eq_mul]

def fuse (μ : Law L) : Law L := by
  refine ⟨Measure.sum (W.component μ),⟨?_⟩⟩
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [W.component_mass]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => integral_nonneg fun u => (W.weight_pos y u).le),
    ← integral_finsetSum _ (fun y _ => compact_int (W.weight_cont y))]
  simp [W.total]

theorem fuse_eval (μ : Law L) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ v, f v ∂(W.fuse μ).toMeasure = ∫ u, W.test f u ∂μ.toMeasure := by
  have hi : Integrable f (Measure.sum (W.component μ)) :=
    compact_int (μ := (W.fuse μ).toMeasure) hf
  change ∫ v, f v ∂Measure.sum (W.component μ) = _
  rw [integral_sum_measure hi,tsum_fintype]
  unfold test
  simp only [W.component_eval μ _ hf]
  exact (integral_finsetSum _ (fun y _ =>
    compact_int ((W.weight_cont y).mul (hf.comp (W.post_cont y))))).symm

theorem fuse_cont : Continuous W.fuse := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  simp only [W.fuse_eval _ f.continuous]
  exact law_cont (W.test_cont f.continuous)

theorem fuse_prior {M : SBM L} {μ : Law L} (hm : M.HasPrior μ) : M.HasPrior (W.fuse μ) := by
  intro a
  rw [W.fuse_eval μ (coord_cont a)]
  simp only [W.test_coord,hm a]

theorem fuse_mono {μ ν : Law L} (h : Astra.Refines μ ν) :
    Astra.Refines (W.fuse μ) (W.fuse ν) := by
  intro f hf
  rw [W.fuse_eval μ hf.1,W.fuse_eval ν hf.1]
  exact h _ (W.preserves hf)

theorem fuse_ge (μ : Law L) : Astra.Refines μ (W.fuse μ) := by
  intro f hf
  rw [W.fuse_eval μ hf.1]
  exact integral_mono (compact_int hf.1) (compact_int (W.test_cont hf.1)) (W.improves hf)

end Side
end Visibility
