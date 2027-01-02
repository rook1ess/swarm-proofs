module
public import Visibility.ClockBurden

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
universe v u
open Real Visibility.Star
variable {L : Type u} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable {T U D s z : ℝ}

universe w
variable {I : Type u} [Fintype I] (R : I → Side L Bool) {C : ℝ}
    (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)


def WindowControl (C D T U r : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
    ∀ sm : Small (t/n) b, ∀ {O : Type v} [Fintype O] (W : Side L O), MomentBound W D →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
      let hu := fun a i => (hw a i).2
      clockLoss M W (simultaneous R) sm hu ht z hd r ≤
        C*windowSize M W (simultaneous R) sm hu z s

theorem window_control (hD : 0 ≤ D) (hT : 0 < T) (hU : 0 ≤ U)
    (hl : d < 1) (hb : 1 < b) (hr : 1 < r)
    (hs : tailRate d b r < 1) :
    ∃ (S : Finset (L → ℝ)) (R : S → Side L Bool) (C : ℝ), 0 < C ∧
      WindowControl.{v} M R hd hw C D T U r :=
  clock_estimate.{v} M hD hT hU hd hl hb hr hs hw

variable {X : Type w} {l : Filter X} {m : X → ℕ} [∀ i, NeZero (m i)] {τ ζ σ : X → ℝ}
    {J : X → Type v} [∀ i, Fintype (J i)] (V : ∀ i, Side L (J i))
    (ht : ∀ i, 0 < τ i) (hs : ∀ i, 0 < σ i) (hz : ∀ i, σ i ≤ ζ i)
    (sm : ∀ i, Small (τ i/m i) b)

include hs hz in
theorem window_jump (hb : d ≤ b) (hr : 1 < r) (hD : 0 ≤ D)
    (hc : WindowControl.{v} M R hd hw C D T U r)
    (hn : Tendsto m l atTop) (ht' : Tendsto τ l (𝓝 t))
    (hT : ∀ᶠ i in l, τ i ≤ T) (hU : ∀ᶠ i in l, ζ i ≤ U)
    (hV : ∀ᶠ i in l, MomentBound (V i) D)
    (he : Tendsto (fun i => windowSize M (V i) (simultaneous R) (nextSmall (sm i) (ht i))
      (fun a j => (hw a j).2) (ζ i) (σ i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, priceJump M (V i) (simultaneous R) (m i) (τ i) (ζ i) ≤
      pulsePotential M (V i) (simultaneous R) (τ i) ((hs i).trans_le (hz i)).le
        (clockLaw M (V i) (simultaneous R) (m i+1) (τ i) (ζ i)) + ε := by
  have hp (i) := ((hs i).trans_le (hz i)).le
  apply pulse_vertex_limit M (simultaneous R) V ht hp sm hw hd hb hr hD hn ht' hU hV _ _ hε
  · have hh := (he.pow 2).const_mul (weightCost (Option I) L)
    rw [zero_pow (by norm_num),mul_zero] at hh
    exact squeeze_zero (fun i => burden_nonneg M (V i) _ _ _ (hp i))
      (fun i => clock_burden M (V i) R _ _ (hs i) (hz i)) hh
  · have hh := he.const_mul C
    rw [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun i => clock_dispersion_nonneg _ _ _ _ _ (hp i) hd hb hr.le
    · filter_upwards [((tendsto_add_atTop_nat 1).comp hn).eventually hc,hT,hU,hV]
        with i ha h₁ h₂ h₃
      dsimp only [Function.comp_apply] at ha
      exact (dispersion_le_loss _ _ _ _ _ (ht i) _ hd r).trans
        (ha _ (ht i) h₁ (nextSmall (sm i) (ht i)) (V i) h₃ _ _ (hs i) (hz i) h₂)

end ReplicaMetric
end Visibility
