module
public import Visibility.MotionLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MarkFlow
variable {r C ε : ℝ}
universe v

theorem vertex_limit (hd : 0 < d) (hb : d ≤ b) (hb' : 1 ≤ b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hC : 0 ≤ C)
    {X : Type*} {l : Filter X} {m : X → ℕ} [∀ i, NeZero (m i)] {T : X → ℝ}
    {J : X → Type v} [∀ i, Fintype (J i)] (V : ∀ i, Side L (J i))
    (hn : Tendsto m l atTop) (ht : Tendsto T l (𝓝 t)) (hp : ∀ᶠ i in l, 0 < T i)
    (hv : ∀ᶠ i in l, MomentBound (V i) C)
    (hD : Tendsto (fun i => (V i).meanDependence M (T i) (m i+1)) l (𝓝 0))
    (hE : Tendsto (fun i => graphDispersion M (V i) (T i) (m i+1) hd b r) l (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ i in l,
      (V i).graphPrice M (T i) (M.iid (m i+1)) - (V i).graphPrice M (T i) (M.iid (m i)) ≤
        (V i).potential M (T i) (averageLaw M (V i) (T i) (m i+1)) + ε := by
  let R := |t|+1
  have hR : 0 < R := by unfold R;positivity
  have hR' : t < R := (le_abs_self t).trans_lt (lt_add_one _)
  obtain ⟨ρ,hp',hρ⟩ := one_site_floor M
  let c := max (max b d⁻¹) 2
  have hc : b ≤ c := (le_max_left ..).trans (le_max_left ..)
  have hi : d⁻¹ ≤ c := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨A,B,_,_,he⟩ := vertex_upper.{v} M R C hd hb hr (half_pos hε)
    hw hp' hρ hc hi (le_max_right ..) hC
  have hh := vertex_error_limit M b d c C A B hp' hn ht hD hE
  filter_upwards [hn.eventually (small_eventually hR hb'),ht.eventually_lt_const hR',hp,hv,
    hh.eventually_lt_const (half_pos hε)] with i hs hT hi' hV hu
  have sm := hs.2.reduce (div_pos hi' hs.1) (div_le_div_of_nonneg_right hT.le hs.1.le)
  apply (he _ _ hi' hT.le sm (V i) hV).trans
  exact (add_le_add le_rfl hu.le).trans_eq (by ring)

end Side
end Visibility
