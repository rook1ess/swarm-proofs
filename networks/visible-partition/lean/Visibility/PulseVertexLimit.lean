module
public import Visibility.PulseIncrement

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


variable {X : Type*} {l : Filter X} {m : X → ℕ} [∀ i, NeZero (m i)] {τ ζ : X → ℝ}
    {J : X → Type v} [∀ i, Fintype (J i)] (V : ∀ i, Side L (J i))
    (ht : ∀ i, 0 < τ i) (hs : ∀ i, 0 ≤ ζ i)
    (sm : ∀ i, Small (τ i/m i) b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

omit [Nonempty L] in
theorem pulse_vertex_limit (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hD : 0 ≤ D)
    (hn : Tendsto m l atTop) (hT : Tendsto τ l (𝓝 t))
    (hU : ∀ᶠ i in l, ζ i ≤ U) (hV : ∀ᶠ i in l, MomentBound (V i) D)
    (hc : Tendsto (fun i => clockBurden M (V i) H (nextSmall (sm i) (ht i))
      (fun a j => (hw a j).2) (ζ i)) l (𝓝 0))
    (he : Tendsto (fun i => clockDispersion M (V i) H (nextSmall (sm i) (ht i))
      (fun a j => (hw a j).2) (ζ i) hd r) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, priceJump M (V i) H (m i) (τ i) (ζ i) ≤
      pulsePotential M (V i) H (τ i) (hs i) (clockLaw M (V i) H (m i+1) (τ i) (ζ i)) + ε := by
  obtain ⟨ρ,hp,hρ⟩ := Side.one_site_floor M
  let c := max (max b d⁻¹) 2
  have hb' : b ≤ c := (le_max_left ..).trans (le_max_left ..)
  have hi : d⁻¹ ≤ c := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨R,_,hh⟩ := H.direct_bound
  have hg := bounded_moments H hh
  obtain ⟨A,B,_,_,h⟩ := pulse_increment.{v} M H hd hb hr (half_pos hε) hw hp hρ hb' hi
    (le_max_right ..) hD (exp_pos _).le hg (t+1) U
  have hx := Side.vertex_error_limit M b d c (D*exp (U*exp (2*R))) A B hp hn hT hc he
  filter_upwards [hU,hV,hT.eventually_lt_const (lt_add_one t),
    hx.eventually_lt_const (half_pos hε)] with i hu hv ht' hx'
  apply (h (m i) (τ i) (ht i) ht'.le (sm i) (V i) hv (ζ i) (hs i) hu).trans
  exact (add_le_add le_rfl hx'.le).trans_eq (by ring)

end ReplicaMetric
end Visibility
