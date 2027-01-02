module
public import Visibility.PosteriorInterval

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L)
  {t : ℝ} (hS : M.PosteriorSupport t) (ht : 0 < t) (hR : M.RootError t) (f : L → ℝ)

include hS in
theorem invisible_of_support (he : energy f (M.rightLaw t).val = 0) : M.Invisible t f := by
  intro x
  obtain ⟨B,hB,hf⟩ := bounded f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd := (show 0 < ε^2/2 by positivity)
  have h := hS (fun _ => t) tendsto_const_nhds (energy f) (energy_cont f) 0
    (fun a ha => (energy_mono f ha.2.2).trans_eq he) _ hd
  have hl := (step_zero (Fintype.card L:ℝ)).const_mul (B^2)
  rw [mul_zero] at hl
  obtain ⟨m,hm,hs,hc⟩ := ((eventually_gt_atTop (0:ℕ)).and (h.and (hl.eventually_lt_const hd))).exists
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [sample_energy,zero_add] at hn
  rw [Real.dist_eq,sub_zero,← sq_lt_sq₀ (abs_nonneg _) hε.le,sq_abs]
  exact (M.gain_pinned _ _ hf hm hn' (x n)).trans_lt
    (by unfold rootStep at hc; linarith)

include ht hR hS

theorem left_control (he : energy f (M.leftLaw t).val = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, Local t s ∧ ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, M.pinned (s n) f m n ≤ δ := by
  obtain ⟨c,hc,h⟩ := M.pen_left ht f (show 0 < δ/3 by positivity)
  obtain ⟨k,_,hk⟩ := M.window_slope ht hR (show 0 < δ/3/c by positivity)
  let s := fun n => t-rootStep k n
  have hs : Tendsto s atTop (𝓝 t) := by
    have hl := (tendsto_const_nhds (x := t)).sub (step_zero k)
    rw [sub_zero] at hl
    exact hl
  let F := fun μ => energy f μ - c * M.H μ
  have hf : Continuous F := (energy_cont _).sub (continuous_const.mul M.H_cont)
  have hu := hS s hs F hf (δ/3 - c*M.H (M.leftLaw t).val)
    (fun x hx => by unfold F; linarith [h x hx]) (δ/3) (by positivity)
  refine ⟨s,(step_window k t).1,?_⟩
  filter_upwards [hu,hk] with m hu' hk'
  filter_upwards [hu',hk'] with n hn hkn
  unfold F at hn
  rw [sample_sub,sample_scale,sample_H,sample_energy] at hn
  have he' := mul_le_mul_of_nonneg_left hkn.1 hc.le
  rw [mul_add,mul_div_cancel₀ _ hc.ne'] at he'
  unfold s at *
  linarith

theorem right_control (he : 0 < energy f (M.rightLaw t).val) :
    ∃ s, Local t s ∧ ∃ b : ℝ, 0 < b ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, b ≤ M.pinned (s n) f m n := by
  let δ := energy f (M.rightLaw t).val / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc,h⟩ := M.pen_right ht f hδ
  obtain ⟨k,_,hk⟩ := M.window_slope ht hR (show 0 < δ/c by positivity)
  let s := fun n => t+rootStep k n
  have hs : Tendsto s atTop (𝓝 t) := by
    have hl := (tendsto_const_nhds (x := t)).add (step_zero k)
    rw [add_zero] at hl
    exact hl
  let F := fun μ => c*M.H μ - energy f μ
  have hf : Continuous F := (continuous_const.mul M.H_cont).sub (energy_cont _)
  have hu := hS s hs F hf (δ+c*M.H (M.rightLaw t).val-energy f (M.rightLaw t).val)
    (fun x hx => by unfold F; linarith [h x hx]) δ hδ
  refine ⟨s,(step_window k t).2,δ,hδ,?_⟩
  filter_upwards [hu,hk] with m hu' hk'
  filter_upwards [hu',hk'] with n hn hkn
  unfold F at hn
  rw [sample_sub,sample_scale,sample_H,sample_energy] at hn
  have he' := mul_le_mul_of_nonneg_left hkn.2 hc.le
  rw [mul_add,mul_div_cancel₀ _ hc.ne'] at he'
  unfold s δ at *
  linarith

theorem left_limsup (he : energy f (M.leftLaw t).val = 0) {ε : ℝ} (hε : 0 < ε) :
    limsup (M.opt t f ε) atTop < 1 := by
  obtain ⟨B,hB,hf⟩ := bounded f
  let δ := (ε/2)^2 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs,h⟩ := M.left_control hS ht hR f he hδ
  have hl := (step_zero (Fintype.card L:ℝ)).const_mul (B^2)
  rw [mul_zero] at hl
  obtain ⟨m,hm,hs',hc⟩ := ((eventually_gt_atTop (0:ℕ)).and (h.and (hl.eventually_lt_const hδ))).exists
  apply M.pinned_upper t f ht hs hm hε hf
  filter_upwards [hs'] with n hn
  unfold δ at *
  unfold rootStep at hc
  linarith

theorem left_necessary (h : M.High t f) : 0 < energy f (M.leftLaw t).val := by
  by_contra! hh
  obtain ⟨ε,hε,h'⟩ := (M.high_iff _ _).mp h
  have hc := M.left_limsup hS ht hR f (le_antisymm hh (energy_nonneg _ _)) hε
  exact hc.ne (h'.limsup_eq)

theorem right_iff : M.Mean t f ↔ 0 < energy f (M.rightLaw t).val := by
  constructor
  · intro h
    by_contra! hh
    exact (M.invisible_of_support hS f (le_antisymm hh (energy_nonneg _ _))).not_mean _ _ _ h
  · intro he
    obtain ⟨s,hs,b,hb,h⟩ := M.right_control hS ht hR f he
    obtain ⟨m,hm,hh⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
    exact M.pinned_lower _ _ ht hs hm hb hh

theorem between_case (hl : energy f (M.leftLaw t).val = 0)
    (hr : 0 < energy f (M.rightLaw t).val) : M.Intermediate t f := by
  obtain ⟨a,ha,h⟩ := (M.mean_iff t f).mp ((M.right_iff hS ht hR f).mpr hr)
  refine ⟨a,ha,fun ε hε hε' => ?_⟩
  obtain ⟨b,hb,hb'⟩ := h ε hε hε'
  exact ⟨hb.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le _ (M.opt_le t f ε)) hb'),
    M.left_limsup hS ht hR f hl hε⟩

end SBM
end Visibility
