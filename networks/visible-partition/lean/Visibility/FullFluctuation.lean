module
public import Visibility.DispersionEstimate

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

def markedData (t : ℝ) (x : Labels n L) :=
  ((W.column n).kernel x).bind (fun _ => M.channel t x)

def averageLaw (t : ℝ) (n : ℕ) [NeZero n] := population M (markedData M W (n := n) t)

def graphDispersion (t : ℝ) (n : ℕ) [NeZero n] (hd : 0 < d) (b r : ℝ) :=
  W.fullEval M (n := n) t (fun P => radius (gap (emp P) (averageLaw M W t n)) hd b r ^ 2)

def graphVariance (t : ℝ) (n : ℕ) [NeZero n] (S : Finset (L → ℝ)) :=
  ∑ g ∈ S, W.fullEval M (n := n) t
    (fun P => (readout (emp P) g-readout (averageLaw M W t n) g)^2)

theorem variance_eq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (S : Finset (L → ℝ)) :
    graphVariance M W t n S =
      varianceSum ((M.iid n).output (markedData M W t)) (history M (markedData M W t)) S := by
  unfold graphVariance varianceSum
  apply Finset.sum_congr rfl
  intro g _
  rw [W.full_append M sm hu]
  rfl

theorem average_prior (t : ℝ) (n : ℕ) [NeZero n] :
    M.HasPrior (averageLaw M W t n) := population_prior M _

theorem uniform_fluctuation {T : ℝ} (hT : 0 < T)
    (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (C : ℝ), (∀ g ∈ S, Box d b g) ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ {Z : Type v} [Fintype Z] (R : Side L Z),
      graphDispersion M R t (n+1) hd b r +
        radius (errorMap M R ht.le (averageLaw M R t (n+1))) hd b r ^ 2 ≤
      C*(√(1/n+R.meanDependence M t (n+1)) + graphVariance M R t (n+1) S) := by
  obtain ⟨S,C,hS,hc,he⟩ := compression M hd hb hr hw T
  obtain ⟨K,hK,hk⟩ := uniform_radius M hT hd hb.le hr
  obtain ⟨d₀,B,_,hB,hb'⟩ := M.two_sided_bound
  refine ⟨S,fluctuationCost T b C K (Fintype.card L) S.card,hS,by unfold fluctuationCost;positivity,?_⟩
  filter_upwards [hk,(tendsto_add_atTop_nat 1).eventually (small_eventually hT hB),
    eventually_gt_atTop (0:ℕ)] with n hh hs hn
  have : NeZero n := ⟨hn.ne'⟩
  intro s h₁ h₂ Z _ R
  let L₀ := markedData M R (n := n+1) s
  let P := (M.iid (n+1)).output L₀
  let m := history M L₀
  have sm := hs.2.reduce (div_pos h₁ hs.1) (div_le_div_of_nonneg_right h₂ hs.1.le)
  have hu (a i) := (hb' a i).2
  let D := R.meanDependence M s (n+1)
  let V := varianceSum P m S
  let A := √(1/n+D)+V
  have hD : 0 ≤ D := expect_nonneg _ fun _ => expect_nonneg _ fun _ => dependence_nonneg _ _ _
  have hv : 0 ≤ V := varianceSum_nonneg _ _ _
  have ha (a : L) : spread P m (position a) ≤ 4*A := by
    apply (center_spread M L₀ a).trans
    rw [Nat.cast_succ,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((Side.inverse_sqrt hD n).1.trans (le_add_of_nonneg_right hv)) (by norm_num)
  have he' : defectCost P m M R hd h₁.le b r ≤ K*A := by
    have hh' := hh s h₁ h₂ R
    rw [R.full_append M sm hu] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hK.le)
  rw [graphDispersion,R.full_append M sm hu,variance_eq M R sm hu]
  exact dispersion_estimate P m M R hd hb.le hr.le S h₁.le h₂ hw hS hc
    (he s h₁.le h₂ R) ha (le_add_of_nonneg_left (sqrt_nonneg _)) he'

end ReplicaMetric
end Visibility
