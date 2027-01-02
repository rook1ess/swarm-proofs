module
public import Visibility.RadiusRisk

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open Pin SBM Astra.Binary
universe v
variable [DecidableEq L] (M : SBM L)

theorem full_radius {t B R : ℝ} (ht : 0 ≤ t) (sm : Small (t/k) B)
    (hu : ∀ a i, M.kernel a i ≤ B) {Y : Type*} [Fintype Y] (W : Side L Y) [NeZero k]
    (hC : 0 ≤ R) (he : ∀ f : C(Msg L,ℝ), ‖f‖ ≤ 1 → (∀ u v, |f u-f v| ≤ distance₁ u v) →
      W.fullEval M (n := k) t (fun P => W.discrepancy M t f (emp P) ^ 2) ≤ R)
    (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) {N : ℕ} (hN : b ≤ d/(2*(1+r))*N) :
    W.fullEval M (n := k) t (fun P => radius (errorMap M W ht (emp P)) hd b r ^ 2) ≤
      (8*∑' j, geometricCost N (Fintype.card L) b r j)*R := by
  let K := ((W.column k).append (M.network sm hu)).kernel
  let p := (M.iid k).output K
  let A := fun z => errorMap M W ht (emp ((M.iid k).posterior K z))
  have h : SmallTests p A R := by
    intro f hf hl
    have hh := he f hf hl
    rw [W.full_append M sm hu] at hh
    exact hh
  rw [W.full_append M sm hu]
  exact radius_risk p A h hC hd hb hr hN

theorem uniform_radius {T : ℝ} (hT : 0 < T) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y),
      W.fullEval M (n := n+1) t (fun P => radius (errorMap M W ht.le (emp P)) hd b r ^ 2) ≤
      K*√(1/n+W.meanDependence M t (n+1)) := by
  obtain ⟨K,hK,hk⟩ := Side.uniform_posterior M hT
  obtain ⟨d₀,B,_,hB,hw⟩ := M.two_sided_bound
  have hv : 0 < d/(2*(1+r)) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (b/(d/(2*(1+r))))
  have hn : b ≤ d/(2*(1+r))*N := by rw [mul_comm]; exact ((div_lt_iff₀ hv).mp hN).le
  let A := 8*∑' j, geometricCost N (Fintype.card L) b r j
  refine ⟨max 1 (A*K),zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hk,(tendsto_add_atTop_nat 1).eventually (small_eventually hT hB)]
    with n he hs
  intro t ht hu Y _ W
  have sm := hs.2.reduce (div_pos ht hs.1) (div_le_div_of_nonneg_right hu hs.1.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
  rw [mul_assoc]
  exact full_radius M ht.le sm (fun a i => (hw a i).2) W (by positivity)
    (he t ⟨ht,hu⟩ W) hd hb hr hn

end ReplicaMetric
end Visibility
