module
public import Visibility.RankOneGraph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}


def chord (μ ν : Law L) (s : ℝ) : Law L :=
  pooled (coin s) (fun i => if i then ν else μ)

theorem chord_eval (μ ν : Law L) (s : ℝ) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂(chord μ ν s).toMeasure = (1-clip s)*(∫ u, f u ∂μ.toMeasure) +
      clip s*(∫ u, f u ∂ν.toMeasure) := by
  rw [chord,pooled_eval _ _ hf]
  simp [coin,expect,add_comm]

theorem chord_cont (μ ν : Law L) : Continuous (chord μ ν) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  simp_rw [fun s => chord_eval μ ν s f.continuous]
  unfold clip
  fun_prop

theorem chord_start (μ ν : Law L) : chord μ ν 0 = μ := by
  apply Visibility.Star.ext_law
  intro f
  unfold Visibility.Star.eval
  rw [chord_eval _ _ _ f.continuous,clip_eq le_rfl zero_le_one]
  ring

theorem chord_finish (μ ν : Law L) : chord μ ν 1 = ν := by
  apply Visibility.Star.ext_law
  intro f
  unfold Visibility.Star.eval
  rw [chord_eval _ _ _ f.continuous,clip_eq zero_le_one le_rfl]
  ring

theorem chord_prior (M : SBM L) (hm : M.HasPrior μ) (hn : M.HasPrior ν) (s : ℝ) :
    M.HasPrior (chord μ ν s) := by
  intro a
  rw [chord_eval _ _ _ (coord_cont a),hm a,hn a]
  ring

theorem chord_step (μ ν : Law L) (s z : ℝ) {f : Msg L → ℝ} (hf : Continuous f) :
    (∫ u, f u ∂(chord μ ν z).toMeasure) - (∫ u, f u ∂(chord μ ν s).toMeasure) =
      (clip z-clip s)*((∫ u, f u ∂ν.toMeasure) - ∫ u, f u ∂μ.toMeasure) := by
  rw [chord_eval _ _ _ hf,chord_eval _ _ _ hf]
  ring

theorem slope_of_factor {f g : ℝ → ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hg : Continuous g) (he : ∀ z, f z-f s = (clip z-clip s)*g z) :
    HasDerivAt f (g s) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Tendsto (fun y : ℝ => s+y) (𝓝[≠] 0) (𝓝 s) := by
    have hi : Tendsto (fun y : ℝ => y) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using hi.const_add s
  apply (hg.continuousAt.tendsto.comp hc).congr'
  filter_upwards [self_mem_nhdsWithin,hc.eventually (isOpen_Ioo.mem_nhds hs)]
    with y hy hy'
  have hn : y ≠ 0 := hy
  simp only [Function.comp_apply,he,clip_eq hs.1.le hs.2.le,
    clip_eq hy'.1.le hy'.2.le,add_sub_cancel_left,smul_eq_mul]
  field_simp

end Leaf
end Visibility
