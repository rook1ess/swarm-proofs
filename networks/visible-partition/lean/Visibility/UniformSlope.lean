module
public import Visibility.SlopeConstant

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

universe v

/-- Genuine normalized output KL, its graph derivative and the marked BP equation,
simultaneously over all finite strictly positive single-site experiments. -/
theorem uniform_slope {T : ℝ} (hT : 0 < T)
    (hd : 0 < d) (hb : d < b) (hb' : 1 ≤ b) (hr : 1 < r)
    (hs : tailRate d b r < 1) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (C : ℝ), (∀ g ∈ S, Box d b g) ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ {Z : Type v} [Fintype Z] (R : Side L Z),
      HasDerivAt (fun s => graphCost M R s (n+1)) (graphSlope M R t (n+1)) t ∧
      |graphSlope M R t (n+1) - M.H (averageLaw M R t (n+1))| +
        (graphDispersion M R t (n+1) hd b r +
         radius (errorMap M R ht.le (averageLaw M R t (n+1))) hd b r ^ 2) ≤
      C*(√(1/n+R.meanDependence M t (n+1)) + graphVariance M R t (n+1) S) := by
  obtain ⟨S,K,hS,hK,hm⟩ := uniform_fluctuation M hT hd hb hr hw
  have hp := factor_nonneg hT hd hb' (Fintype.card L)
  have hq := cost_nonneg hd hb.le hs
  refine ⟨S,slopeFactor T d b (Fintype.card L)+(pairCost d b r/2+1)*K,hS,by positivity,?_⟩
  filter_upwards [hm,(tendsto_add_atTop_nat 1).eventually (small_eventually hT hb'),
    eventually_gt_atTop (0:ℕ)] with n hh hn hn'
  have : NeZero n := ⟨hn'.ne'⟩
  intro s h₁ h₂ Z _ R
  have sm := hn.2.reduce (div_pos h₁ hn.1) (div_le_div_of_nonneg_right h₂ hn.1.le)
  have hv : 0 ≤ graphVariance M R s (n+1) S := by
    rw [variance_eq M R sm (fun a i => (hw a i).2)]
    exact varianceSum_nonneg _ _ _
  exact ⟨graph_cost_deriv M R sm (fun a i => (hw a i).2),
    combine_slope (independent_rate M R hd hb' sm h₂ hw)
      (graph_entropy_gap M R hd hb.le hr.le sm hw hs) (hh s h₁ h₂ R) (sq_nonneg _) hv hp
        (div_nonneg hq zero_le_two)⟩

end ReplicaMetric
end Visibility
