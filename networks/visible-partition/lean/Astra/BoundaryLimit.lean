module

public import Astra.ValueLimit

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {α : Type} {l : Filter α} {X : α → Sym L}

theorem barrier_test (S : Sym L) (hq : 5 ≤ Fintype.card L) {u v : ℝ} (h : u < v)
    (hk : v*S.r^2 < 1)
    (he : 64*qreal L^3*S.F v < S.r^2*(1-v*S.r^2)^2*(v-u)) :
    u < S.threshold := by
  by_contra! hh
  have hm := S.numeric_growth hq (hh.trans h.le)
  have hi : 1-v*S.r^2 ≤ 1-S.threshold*S.r^2 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (hh.trans h.le) (sq_nonneg _)) _
  have ha := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hk.le) hi 2) (sq_nonneg S.r)
  have hb := mul_le_mul ha (sub_le_sub_left hh v) (sub_nonneg.mpr h.le)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact he.not_ge (hb.trans hm)

/-- Continuity in the signal parameter at every point of the open interval. -/
theorem threshold_limit (hq : 5 ≤ Fintype.card L)
    (hx : Tendsto (fun a => (X a).r) l (𝓝 S.r)) :
    Tendsto (fun a => (X a).threshold) l (𝓝 S.threshold) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hu S.threshold_pos)
    have h₁ := (le_max_left _ _).trans_lt hv
    have h₂ := (le_max_right _ _).trans_lt hv
    have h₃ := (mul_le_mul_of_nonneg_right hv'.le (sq_nonneg S.r)).trans_lt (S.strict_KS hq)
    have he : 64*qreal L^3*S.F v < S.r^2*(1-v*S.r^2)^2*(v-u) := by
      rw [(S.zero_iff h₂).mpr hv'.le,mul_zero]
      exact mul_pos (mul_pos (sq_pos_of_pos S.hr.1) (sq_pos_of_pos (sub_pos.mpr h₃))) (sub_pos.mpr h₁)
    have ha := (hx.pow 2).const_mul v
    have hb := (Scheme.value_limit hx h₂.le).const_mul (64*qreal L^3)
    have hc := ((hx.pow 2).mul ((ha.const_sub 1).pow 2)).mul_const (v-u)
    obtain ⟨b,hb₁,hb₂⟩ := exists_between he
    filter_upwards [ha.eventually_lt_const h₃,hb.eventually_lt_const hb₁,
      hc.eventually_const_lt hb₂] with a hk hh₁ hh₂
    have hh := hh₁.trans hh₂
    exact (X a).barrier_test hq h₁ hk hh
  intro v hv
  have hp := S.threshold_pos.trans hv
  filter_upwards [(Scheme.value_limit hx hp.le).eventually_const_lt
    ((S.positive_iff hp).mpr hv)] with a ha
  exact ((X a).positive_iff hp).mp ha

end Astra.Sym
