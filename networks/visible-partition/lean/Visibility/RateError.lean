module
public import Visibility.RateFrame
public import Visibility.GraphCriterion
public import Visibility.RegularRecovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The entropy of a network with n vertices differs from its limit by at most a
constant over the root of n, uniformly near every positive density. The two
recovery theorems therefore hold at every positive density.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u

theorem radius_choice {d b : ℝ} (hd : 0 < d) (hb : d ≤ b) :
    ∃ r : ℝ, 1 < r ∧ tailRate d b r < 1 ∧ pathRate d b r < 1 := by
  have hb₀ := hd.trans_le hb
  obtain ⟨r₁,h₁,e₁⟩ := exponent_exists hd hb
  obtain ⟨r₂,h₂,e₂⟩ := exponent_exists (d := (d/b)^2) (b := (b/d)^2) (by positivity)
    (ratio_order hd hb)
  let r := min r₁ r₂
  have hr : 1 < r := lt_min h₁ h₂
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have mono {α β x : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hx : r ≤ x) : tailRate α β r ≤ tailRate α β x := by
    have hβ := hα.trans_le hαβ
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hx 2)
      (sub_nonneg.mpr ((div_le_one hβ).mpr hαβ))
  exact ⟨r,hr,(mono hd hb (min_le_left _ _)).trans_lt e₁,
    (mono (α := (d/b)^2) (β := (b/d)^2) (by positivity) (ratio_order hd hb)
      (min_le_right _ _)).trans_lt e₂⟩

variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {t : ℝ}

/-- One sign of the difference is bounded by a constant over the root of the size. -/
theorem one_sided (M : SBM L) (ht : 0 < t) (σ : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s-t| ≤ t/2 →
      turn σ (M.entropy n s-M.F s) ≤ C/√n := by
  obtain ⟨d₀,b₀,hd₀,hb₀,hw₀⟩ := M.two_sided_bound
  let d := min (d₀/2) (1/2)
  let b := max (b₀+1) 2
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d ≤ 1/2 := min_le_right _ _
  have hb₂ : 2 ≤ b := le_max_right _ _
  have hdb : d < b := by linarith only [hd₁,hb₂]
  have hb₁ : 1 ≤ b := by linarith only [hb₂]
  have hb : 0 < b := by linarith only [hb₂]
  have hw' (a i) : M.kernel a i ∈ Set.Ioo d b := by
    have h := hw₀ a i
    have h₁ : d ≤ d₀/2 := min_le_left _ _
    have h₂ : b₀+1 ≤ b := le_max_left _ _
    exact ⟨by linarith only [h.1,h₁,hd₀],by linarith only [h.2,h₂]⟩
  have hw (a i) : M.kernel a i ∈ Set.Icc d b := ⟨(hw' a i).1.le,(hw' a i).2.le⟩
  obtain ⟨r,hr,hp,hs⟩ := radius_choice hd hdb.le
  have hG := coinCap_pos hd hb
  have hc₁ : 0 ≤ markCost d b := by unfold markCost;positivity
  obtain ⟨T,hT,hT₂,hlate⟩ := time_choice ht hG (show 1 ≤ markCost d b+1 by linarith only [hc₁])
  obtain ⟨D,hD,hwide⟩ := budget_choice hT hG ((markCost d b+1)*(2*t))
  obtain ⟨Q,R,C₀,hC₀,hR,hc⟩ := tuned_control.{u,0} M hD.le hT zero_le_one hd
    (by linarith only [hd₁]) (by linarith only [hb₂]) hr hp hw
  have hRt : Tuned d b (simultaneous R) := tuned_simultaneous hd₁ hb₂ hR
  have key : ∃ Ks C₁ : ℝ, 0 < Ks ∧ 0 ≤ C₁ ∧ ∀ h₁ H₁ C₃ : ℝ, h₁ ≤ 1 → moment 1*h₁ ≤ 1 → C₁ ≤ C₃ →
      ∀ c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ (markCost d b),
        c.h^2+c.spreadSize hd hw r+c.offError hd hw r ^ 2 ≤ Ks*c.total hd hw r := by
    by_cases hM : Rich M
    · obtain ⟨Ks,hKs,h⟩ := Contact.smooth (R := R) (T := T) (c₁ := markCost d b) hd hdb hr hw hp hM hD
      exact ⟨Ks,0,hKs,le_rfl,fun h₁ H₁ C₃ hh _ _ c => h h₁ H₁ C₃ hh c⟩
    · obtain ⟨C₁,B,hC₁,_,h⟩ := Contact.flat_strength (R := R) (D := D) (T := T)
        (c₁ := markCost d b) hd hdb hr hw hs hRt hM
      have := Contact.flat_cost hb
      exact ⟨1+10*Contact.flatCost b,C₁,by positivity,hC₁.le,
        fun h₁ H₁ C₃ hh hh' hC c => (h h₁ H₁ C₃ hh hh' hC c).1⟩
  obtain ⟨Ks,C₁,hKs,hC₁,key⟩ := key
  obtain ⟨η,hη,est⟩ := Contact.estimates hd hdb hb₁ hr hw hs hRt hC₀ hKs hc₁ hc
  have hκ := moment_pos 1 (by norm_num)
  let h₁ := min η (min (1/8) (1/(2*moment 1)))
  have hh₁ : 0 < h₁ := lt_min hη (lt_min (by norm_num) (by positivity))
  have hh₂ : h₁ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hh₃ : moment 1*h₁ ≤ 1/2 := by
    have h : h₁ ≤ 1/(2*moment 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  let C₃ := C₁+4*(T*coinCap d b)/h₁^2+1
  have hq : 0 < 4*(T*coinCap d b)/h₁^2 := by positivity
  have hC₃ : 0 < C₃ := by unfold C₃;linarith only [hq,hC₁]
  have hC₃' : C₁ ≤ C₃ := by unfold C₃;linarith only [hq]
  have hcap : 2*(T*coinCap d b) ≤ C₃/2*h₁^2 := by
    have h : 4*(T*coinCap d b)/h₁^2 ≤ C₃ := by unfold C₃;linarith only [hC₁]
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [h]
  obtain ⟨K,Ne,hK,hE⟩ := est h₁ (2*h₁) C₃ (min_le_left _ _) hC₃.le
  obtain ⟨k₀,hk,hsz⟩ := size_choice (T := T+1) (by linarith only [hT]) hb₁ (Ne+1)
  have F : Frame M (simultaneous R) d b D T h₁ C₃ t k₀ :=
    ⟨hd,hd₁,hb₂,hw,hT,hh₁,hC₃,hlate,hwide,hcap,hsz,ht,hT₂⟩
  by_contra hn
  have hV : ∀ C : ℝ, 0 < C → ∃ᶠ n : ℕ in atTop, ∃ s : ℝ, |s-t| ≤ t/2 ∧
      C/√n < turn σ (M.entropy n s-M.F s) := by
    intro C hC hf
    refine hn ⟨C,hC,hf.mono fun n h s hs => ?_⟩
    exact not_lt.mp fun hv => h ⟨s,hs,hv⟩
  choose c hcA hcm hcn hcj hcf using F.contact hV
  have e (i : ℕ) : Contact.Estimates (c i) hd hw r K :=
    hE (c i) (by have := hcm i;omega) (by have := hcn i;omega)
      (key h₁ (2*h₁) C₃ (by linarith only [hh₂]) (by linarith only [hh₃]) hC₃' (c i))
  have hA : Tendsto (fun i => (c i).A) atTop atTop :=
    tendsto_atTop_mono hcA tendsto_natCast_atTop_atTop
  have hpos (i : ℕ) : 0 ≤ (c i).A*(c i).q^4 := by
    have h₁ := (c i).amp
    have h₂ := (c i).scale
    positivity
  have hsmall : Tendsto (fun i => (c i).A*(c i).q^4) atTop (𝓝 0) := by
    have h := (Contact.err_zero hdb.le hr.le e hA).pow 2
    rw [zero_pow (by norm_num)] at h
    exact squeeze_zero hpos (fun i => (e i).amp) h
  have hω : Tendsto (fun i : ℕ => (c i).A*(c i).q^4*(1+T)+3*(1/((i:ℝ)+1))) atTop (𝓝 0) := by
    have h := (hsmall.mul_const (1+T)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3)
    rwa [zero_mul,mul_zero,add_zero] at h
  refine Contact.no_contacts hdb hd₁ hb₂ hr hw' hs hR hD hT hC₀ hc hh₂ hh₃ e hA
    (ω := fun i : ℕ => (c i).A*(c i).q^4*(1+T)+3*(1/((i:ℝ)+1))) (fun i => ?_) hω hcj ?_
  · have := hpos i
    positivity
  · cases σ
    · exact Or.inl hcf
    · exact Or.inr hcf

end Rate

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

/-- The error of the entropy is at most a constant over the root of the size,
uniformly in a window around every positive density. -/
theorem root_error (ht : 0 < t) : M.RootError t := by
  classical
  have : Nonempty L := M.inhabited
  obtain ⟨C₁,h₁,e₁⟩ := Rate.one_sided M ht true
  obtain ⟨C₂,h₂,e₂⟩ := Rate.one_sided M ht false
  refine ⟨max C₁ C₂,t/2,lt_max_of_lt_left h₁,by positivity,?_⟩
  filter_upwards [e₁,e₂] with n f g s hs
  have hf : M.entropy n s-M.F s ≤ C₁/√n := f s hs
  have hg : -(M.entropy n s-M.F s) ≤ C₂/√n := g s hs
  have h₃ : C₁/√n ≤ max C₁ C₂/√n := div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have h₄ : C₂/√n ≤ max C₁ C₂/√n := div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [hf,hg,h₃,h₄]

section recovery
variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
  (π : Grouping L C) (ρ : Grouping L D)

/-- The recovery criteria at every positive density, also where the two partitions differ. -/
theorem recovery_criteria (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (hr : M.Classes ρ (M.rightLaw t).val) (f : L → ℝ) :
    (M.High t f ↔ M.Signal π f) ∧ (M.Mean t f ↔ M.Signal ρ f) ∧
    (¬ M.Signal ρ f ↔ M.Invisible t f) ∧
    (¬ M.Signal π f → M.Signal ρ f → M.Intermediate t f) :=
  M.recovery_of_rate π ρ ht (M.root_error ht) hl hr f

variable [DecidableEq L] {a b : L}

/-- Two labels of one left class cannot be separated, at every positive density. -/
theorem same_class_hidden (ht : 0 < t) (he : (M.leftRel t).r a b) : ¬ M.Separates t a b :=
  M.left_no_pair ht (M.posterior_support ht) (M.root_error ht) he

/-- Two labels can be separated exactly when they lie in different left classes. -/
theorem pair_criterion (ht : 0 < t) : M.Separates t a b ↔ ¬ (M.leftRel t).r a b :=
  ⟨fun hs he => M.same_class_hidden ht he hs,M.pair_sufficient ht⟩
end recovery

end SBM
end Visibility
