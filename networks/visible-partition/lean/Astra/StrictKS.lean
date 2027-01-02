module

public import Astra.Instability

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory
variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)

omit [DecidableEq L] in
theorem interaction_gap {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Law L, d < sqSignal μ → c ≤ S.coupling μ μ/2 := by
  let A := {μ : Law L | d ≤ sqSignal μ}
  have hc : IsCompact A :=
    (isClosed_le continuous_const (spread_cont.div_const (qreal L * (qreal L-1)))).isCompact
  by_cases h : A.Nonempty
  · obtain ⟨μ,hμ,hmin⟩ := hc.exists_isMinOn h (f := fun ν => S.coupling ν ν / 2)
      ((S.coupling_continuous.comp (continuous_id.prodMk continuous_id)).div_const 2).continuousOn
    have hn : μ ≠ trivialLaw L := by
      intro he
      change d ≤ sqSignal μ at hμ
      rw [he,sqSignal,trivial_spread,zero_div] at hμ
      exact hd.not_ge hμ
    exact ⟨_,half_pos (S.coupling_pos hn),fun ν hν => hmin (show ν ∈ A from hν.le)⟩
  · exact ⟨1,zero_lt_one,fun ν hν => False.elim (h ⟨ν,hν.le⟩)⟩

theorem positive_before_ks (hq : 5 ≤ Fintype.card L) :
    ∃ t : ℝ, 0 < t ∧ t*S.r^2 < 1 ∧ 0 < S.F t := by
  have hq' : 5 ≤ qreal L := by unfold qreal; exact_mod_cast hq
  obtain ⟨d,hd,hx⟩ := S.instability hq'
  obtain ⟨c,hc,hg⟩ := S.interaction_gap hd
  have hC := S.slopeBound_pos
  obtain ⟨ε,he,hb⟩ := exists_between (show 0 < min (1/4:ℝ) (c/(64*S.slopeBound)) by positivity)
  rw [lt_min_iff] at hb
  have h₁ : ε*(64*S.slopeBound) < c := (lt_div_iff₀ (by positivity)).mp hb.2
  let s := (1-ε)/S.r^2
  let t := (1-ε/2)/S.r^2
  let z := 16*ε^2
  have hr := pow_pos S.hr.1 2
  have hs : 0 < s := div_pos (by linarith [hb.1]) hr
  have hst : s < t := (div_lt_div_iff_of_pos_right hr).mpr (by linarith)
  have hse : s*S.r^2 = 1-ε := div_mul_cancel₀ _ hr.ne'
  have hte : t*S.r^2 = 1-ε/2 := div_mul_cancel₀ _ hr.ne'
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold z
    exact ⟨by positivity,by nlinarith [hb.1]⟩
  obtain ⟨μ,hf,hi,h⟩ := S.remove_reveals hs.le hst.le hz
  have hm := hg _ (hx ε s z hs.le hz he (by linarith [hb.1]) hse rfl μ hf hi)
  have hlow := (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hst.le)).trans h
  refine ⟨t,hs.trans hst,by linarith,?_⟩
  have hcost : 2*t*z*S.slopeBound < (t-s)*c := by
    apply lt_of_mul_lt_mul_right _ hr.le
    calc
      _ = 32*(1-ε/2)*ε^2*S.slopeBound := by unfold z; rw [← hte]; ring
      _ ≤ 32*ε^2*S.slopeBound := by
        nlinarith [mul_nonneg (pow_pos he 3).le hC.le]
      _ < ε*c/2 := by linarith [mul_lt_mul_of_pos_left h₁ he]
      _ = _ := by linarith [congrArg (fun x => x*c) hte, congrArg (fun x => x*c) hse]
  linarith

/-- Strict Kesten–Stigum gap for the fixed-point variational threshold.
    This proof is independent of the graph-to-variational limit. -/
theorem strict_KS (hq : 5 ≤ Fintype.card L) : S.threshold * S.r^2 < 1 := by
  obtain ⟨t,ht,hs,hp⟩ := S.positive_before_ks hq
  exact (mul_lt_mul_of_pos_right ((S.positive_iff ht).mp hp) (pow_pos S.hr.1 _)).trans hs

theorem threshold_bounds (hq : 5 ≤ Fintype.card L) :
    S.r⁻¹ ≤ S.threshold ∧ S.threshold < (S.r^2)⁻¹ := by
  refine ⟨S.inverse_le,?_⟩
  rw [inv_eq_one_div,lt_div_iff₀ (pow_pos S.hr.1 2)]
  exact S.strict_KS hq

theorem critical_fixed (hq : 5 ≤ Fintype.card L) :
    (∃ μ : Law L, S.Fixed S.threshold μ ∧ μ ≠ trivialLaw L ∧ S.Φ S.threshold μ = 0) ∧
    (∀ μ : Law L, S.Fixed S.threshold μ → S.Φ S.threshold μ ≤ 0) :=
  ⟨S.coexist (S.strict_KS hq),fun _ => S.at_threshold_nonpos⟩

end Astra.Sym
