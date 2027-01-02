module
public import Visibility.UniversalEstimate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {L C J : Type*} [Fintype L] [Fintype C] [Fintype J] {s t : ℝ} {M : SBM L} {Q : SBM C}

def SameShape (M : SBM L) (s : ℝ) (Q : SBM C) (t : ℝ) :=
  ∃ e : L ≃ C, (∀ i, M.prior.weight i = Q.prior.weight (e i)) ∧
    ∀ i j, s*M.kernel i j = t*Q.kernel (e i) (e j)

namespace SameShape
variable {y : Estimate} {n : ℕ} {R : ℝ}

theorem refl (M : SBM L) (s : ℝ) : SameShape M s M s :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩

theorem symm (h : SameShape M s Q t) : SameShape Q t M s := by
  obtain ⟨e,hp,hk⟩ := h
  refine ⟨e.symm,fun i => ?_,fun i j => ?_⟩
  · simpa using (hp (e.symm i)).symm
  · simpa using (hk (e.symm i) (e.symm j)).symm

theorem trans {P : SBM J} {u : ℝ} (h : SameShape M s Q t) (h' : SameShape Q t P u) :
    SameShape M s P u := by
  obtain ⟨e,he,hk⟩ := h
  obtain ⟨v,hv,hh⟩ := h'
  exact ⟨e.trans v,fun i => (he i).trans (hv _),fun i j => (hk i j).trans (hh _ _)⟩

theorem fit (h : SameShape M s Q t) (he : Fits Q t y n R) : Fits M s y n R := by
  obtain ⟨e,hp,hk⟩ := h
  obtain ⟨v,r,b,hr,hb,ht,h₁,h₂⟩ := he
  refine ⟨e.trans v,r,b,hr,hb,ht,fun i => ?_,fun i j => ?_⟩
  · rw [hp]
    exact h₁ _
  · rw [hk]
    exact h₂ _ _

end SameShape

def NearShape (M : SBM L) (s : ℝ) (Q : SBM C) (t : ℝ) (e : L ≃ C) (δ : ℝ) :=
  (∀ i, |M.prior.weight i - Q.prior.weight (e i)| ≤ δ) ∧
    ∀ i j, |s*M.kernel i j - t*Q.kernel (e i) (e j)| ≤ δ

theorem common_fit {y : Estimate} {n : ℕ} {R : ℝ} (hn : 0 < n)
    (h : Fits M s y n R) (h' : Fits Q t y n R) :
    ∃ e, NearShape M s Q t e (2*(R/Real.sqrt n)) := by
  obtain ⟨u,a,b,ha,hb,hr,hp,hk⟩ := h
  obtain ⟨v,c,d,hc,hd,hs,hq,hl⟩ := h'
  have he : 0 < Real.sqrt n := by positivity
  have h₁ := (le_div_iff₀' he).mpr hr
  have h₂ := (le_div_iff₀' he).mpr hs
  let e := u.trans v.symm
  have hh (i) : v (e i) = u i := v.apply_symm_apply _
  refine ⟨e,fun i => ?_,fun i j => ?_⟩
  · have h' := hq (e i)
    rw [hh] at h'
    apply (abs_sub_le _ (y.prop (u i)) _).trans
    rw [abs_sub_comm _ (y.prop _)]
    linarith only [h',hp i,h₁,h₂,hb,hd]
  · have h' := hl (e i) (e j)
    rw [hh,hh] at h'
    apply (abs_sub_le _ (y.strength (u i) (u j)) _).trans
    rw [abs_sub_comm _ (y.strength _ _)]
    linarith only [h',hk i j,h₁,h₂,ha,hc]

theorem shape_gap (h : ¬ SameShape M s Q t) (e : L ≃ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ≤ δ, ¬ NearShape M s Q t e ε := by
  by_cases hp : ∀ i, M.prior.weight i = Q.prior.weight (e i)
  · have hk : ¬ ∀ i j, s*M.kernel i j = t*Q.kernel (e i) (e j) :=
      fun he => h ⟨e,hp,he⟩
    push Not at hk
    obtain ⟨i,j,he⟩ := hk
    have h₁ := abs_pos.mpr (sub_ne_zero.mpr he)
    exact ⟨_,half_pos h₁,fun _ hu hf => (half_lt_self h₁).not_ge ((hf.2 i j).trans hu)⟩
  · push Not at hp
    obtain ⟨i,he⟩ := hp
    have h₁ := abs_pos.mpr (sub_ne_zero.mpr he)
    exact ⟨_,half_pos h₁,fun _ hu hf => (half_lt_self h₁).not_ge ((hf.1 i).trans hu)⟩

def guardRadius (n : ℕ) := Real.sqrt (Real.sqrt n)

theorem radius_large : Tendsto guardRadius atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem disjoint_fit (h : ¬ SameShape M s Q t) :
    ∀ᶠ n in atTop, ∀ y, Fits M s y n (guardRadius n) → ¬ Fits Q t y n (guardRadius n) := by
  classical
  have ht : Tendsto (fun n => 2*(guardRadius n/Real.sqrt n)) atTop (𝓝 0) := by
    have hh := radius_large.const_div_atTop (2:ℝ)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : 0 < guardRadius n := by unfold guardRadius; positivity
    have hs : guardRadius n ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
    change 2/guardRadius n = _
    rw [← hs]
    field_simp
  have he : ∀ᶠ n : ℕ in atTop, ∀ e, ¬ NearShape M s Q t e (2*(guardRadius n/Real.sqrt n)) := by
    apply eventually_all.mpr
    intro e
    obtain ⟨δ,hδ,he⟩ := shape_gap h e
    exact (ht.eventually_lt_const hδ).mono fun _ hx => he _ hx.le
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn' y h₁ h₂
  obtain ⟨e,hf⟩ := common_fit hn' h₁ h₂
  exact hn e hf

end Visibility
