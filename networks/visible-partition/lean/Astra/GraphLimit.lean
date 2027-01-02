module

public import Astra.Comparison

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

theorem unitRate_limit : Tendsto unitRate atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1

namespace Comp
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
  {T η : ℝ}

theorem regime_eventually (hT : 0 ≤ T) (hp : 0 < η) (hh : η ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (m : ℕ) (_ : NeZero m) (R : ℝ), Regime S n m T η η η R ∧ (m:ℝ)/n ≤ 2*η := by
  let R := 2+4*T*S.markBound/η
  have hb := S.markBound_pos
  have hr : 1 ≤ R := by unfold R; linarith [show 0 ≤ 4*T*S.markBound/η by positivity]
  have hc : 0 < contactConst S.markBound η := by unfold contactConst; positivity
  have h₁ := unitRate_limit.const_mul (η+1)
  have h₂ := (unitRate_limit.const_mul (R+6)).mul_const S.markBound
  have h₃ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp
  have h₄ := h₃.const_div_atTop S.markBound
  simp only [mul_zero,zero_mul] at h₁ h₂
  filter_upwards [ready_eventually S T (zero_le_one.trans hr) hc hp hp,
    h₁.eventually_le_const hp,h₂.eventually_le_const hp,h₄.eventually_le_const hp,
    count_scale hp hh] with n hn hsize hcost hw hk
  intro nn
  obtain ⟨m,hm,hmn,hl,hu⟩ := hk
  let mi : NeZero m := ⟨hm.ne'⟩
  have hnp := zero_lt_one.trans_le (real_size n)
  have hbound : 4*T*S.markBound ≤ η*(R-1)^2 := by
    have hh' : 4*T*S.markBound = η*(R-2) := by unfold R; field_simp; ring
    rw [hh']
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (R-3/2)]) hp.le
  have hwin : S.markBound/m ≤ η :=
    (div_le_div_of_nonneg_left hb.le (mul_pos hp hnp) hl).trans hw
  exact ⟨m,mi,R,⟨hn,hp,hl,hmn,hwin,hp,hp,hr,hbound,hsize,hcost⟩,
    (div_le_iff₀ hnp).mpr hu⟩

end Comp

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)

/-- Uniform convergence on bounded intervals for the Bernoulli simple graph,
    relative to the unperturbed maximum over all Borel BP fixed points. -/
theorem uniform_limit {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0:ℝ) T, |S.D n t - S.F t| < ε := by
  obtain ⟨η,hp,hh,he⟩ := small_factor hε (2+4*T^2+8*T+2*(5*S.markBound+4))
  have hsmall := unitRate_limit.pow 2
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hsmall
  filter_upwards [Comp.regime_eventually S hT hp hh,
    hsmall.eventually_le_const hp,eventually_gt_atTop 0] with n hn hs hnp
  let ni : NeZero n := ⟨hnp.ne'⟩
  obtain ⟨m,mi,R,hr,hk⟩ := hn
  intro t ht
  refine (Comp.compare hr ht).trans_lt ?_
  have hb := S.markBound_pos
  have hρ := mul_le_mul_of_nonneg_right hk (show 0 ≤ 5*S.markBound+4 by positivity)
  linarith

theorem graph_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => S.D n t) atTop (𝓝 (S.F t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact (S.uniform_limit ht hε).mono fun n hn => by
    rw [Real.dist_eq]
    exact hn t ⟨ht,le_rfl⟩

theorem graph_limit_succ {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => S.D (k+1) t) atTop (𝓝 (S.F t)) :=
  (S.graph_limit ht).comp (tendsto_add_atTop_nat 1)

end Sym
end Astra
