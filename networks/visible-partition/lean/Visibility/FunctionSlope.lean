module
public import Visibility.CoverDerivative

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

theorem slope_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F G : ℝ → C(X,ℝ)) (s : ℝ) (hg : ContinuousAt G s)
    (h : ∀ᶠ t in 𝓝 s, ∀ x : X, HasDerivAt (fun y => F y x) (G t x) t) :
    HasDerivAt F (G s) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hl⟩ := Metric.eventually_nhds_iff.mp (h.and
    (hg.eventually (Metric.ball_mem_nhds (G s) (half_pos hε))))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ)] with z hz he
  have hx : z ≠ 0 := hz
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro x
  let f := fun y => F y x-y*G s x
  let g := fun y => G y x-G s x
  have hh (y) (hy : y ∈ Metric.ball s δ) :
      HasDerivWithinAt f (g y) (Metric.ball s δ) y := by
    have hd : HasDerivAt (fun t => t*G s x) (G s x) y := by
      simpa only [one_mul] using (hasDerivAt_id' y).mul_const (G s x)
    exact (((hl hy).1 x).fun_sub hd).hasDerivWithinAt
  have hu (y) (hy : y ∈ Metric.ball s δ) : ‖g y‖ ≤ ε/2 := by
    have hw : dist (G y) (G s) < ε/2 := (hl hy).2
    rw [dist_eq_norm] at hw
    exact ((G y-G s).norm_coe_le_norm x).trans hw.le
  have hi : s+z ∈ Metric.ball s δ := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    simpa [Metric.mem_ball,dist_eq_norm] using he
  have hs := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le hh hu
    (Metric.mem_ball_self hδ) hi
  change ‖z⁻¹*(F (s+z) x-F s x)-G s x‖ ≤ _
  rw [show z⁻¹*(F (s+z) x-F s x)-G s x = (f (s+z)-f s)/z by
    unfold f;field_simp;ring,norm_div,div_le_iff₀ (norm_pos_iff.mpr hx)]
  rw [add_sub_cancel_left] at hs
  exact hs

end ReplicaMetric
end Visibility
