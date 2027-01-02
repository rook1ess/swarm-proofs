module
public import Visibility.QuadraticAbsorption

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


universe v w
variable [Nonempty L] [DecidableEq L]

include hb hr hw

/-- Quantitative separation of ordered approximate fixed points, with the
quadratic form normalized as twice the quadratic extension of H. -/
theorem ordered_quadratic (hR : Rich M) (hp : tailRate d b r < 1)
    (T U : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ {Z : Type w} [Fintype Z] (H : Side L Z), reveals H →
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν), Astra.Refines μ ν →
    ∀ s z : ℝ, 0 ≤ s → s ≤ z → z ≤ U →
      let E := radius (gap ν (clockBP M W H ht hn z)) hd b r +
        radius (gap μ (clockBP M W H ht hm s)) hd b r
      radius (gap ν μ) hd b r ^ 2 + (z-s)^2 ≤
        K*(pair (gap ν μ) (gap ν μ) (entropyPair M) + E^2) := by
  obtain ⟨A,hA,ha⟩ := marked_child.{v,w} M T U hc
  obtain ⟨B,hB,hb'⟩ := clock_separation.{v,w} M hR T U hc
  obtain ⟨K,_,hk⟩ := clock_movement.{v,w} M hd hb hr hw T U
  have hn := cost_nonneg hd hb.le hp
  have hp' : 0 < 1+2*pairCost d b r := by positivity
  obtain ⟨L₀,hL,hq⟩ := quadratic_absorption (K := K) T hA hB hp'
  refine ⟨L₀,hL,?_⟩
  intro Y _ W hW Z _ H hH t ht ht' μ ν hm hn' ho s z hs hz hu E
  have hd' (D : Dual L) := radius_nonneg D hd hb.le hr.le
  have he : 0 ≤ E := add_nonneg (hd' _) (hd' _)
  have hf := ha t ht ht' W hW H hm hn' ho s z hs hz hu
  have hg := hb' W hW H hH t ht ht' hm hn' ho s z hs hz hu
  have hl := hk W H t ht ht' hm hn' ho s z hs hz hu
  apply hq _ t (variation M μ ν) _ E _ _ _ (hd' _) ht ht' he (pair_positive M ho) hl hf hg
  apply pair_drift M hd hb hr hw hp (pair_positive M ho)
  unfold E
  rw [radius_symm hd hb.le hr.le ν,radius_symm hd hb.le hr.le μ]
  exact perturbation hd hb hr _ _ _ _

end Ordered
end Visibility
