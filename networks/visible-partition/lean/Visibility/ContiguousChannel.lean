module
public import Visibility.TransferKL
public import Visibility.EventFloor

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
variable {X Y : Type*} [Fintype X] [Fintype Y] (P : FiniteLaw X) (K : X → FiniteLaw Y)
    (A : Y → Prop) {δ : ℝ}

theorem dim_lower (_hδ : 0 ≤ δ) :
    δ*(1-prob P (dim K A δ)) ≤ prob (P.output K) A := by
  rw [← prob_compl,prob,prob,output_expect,← expect_mul_left]
  apply expect_mono
  intro x
  by_cases h : dim K A δ x
  · rw [hit,ite_eq_right (not_not.mpr h),mul_zero]
    exact prob_nonneg (K x) A
  · change _ ≤ prob (K x) A
    rw [hit,ite_eq_left h,mul_one]
    exact (lt_of_not_ge h).le

theorem dim_upper_prob (hδ : 0 ≤ δ) :
    prob (P.output K) A ≤ δ + prob P (fun x => ¬ dim K A δ x) := by
  rw [prob,output_expect,prob,← P.expect_const δ,← expect_add]
  apply expect_mono
  intro x
  change prob (K x) A ≤ _
  by_cases h : dim K A δ x
  · exact le_add_of_le_of_nonneg h (hit_mem _ _).1
  · rw [hit,P.expect_const,ite_eq_left h]
    exact (prob_le _ _).trans (le_add_of_nonneg_left hδ)

end NoiseFloor

open NoiseFloor
abbrev GraphChannel := ∀ n : ℕ, Graph n → FiniteLaw (Graph n)

def Pushes (P : GraphLaw) (K : GraphChannel) (Q : GraphLaw) :=
  ∀ᶠ n in atTop, (P n).output (K n) = Q n

variable {P Q P' Q' : GraphLaw} {K : GraphChannel}

theorem Contiguous.channel (h : Contiguous Q' P') (hp : Pushes P' K P) (hq : Pushes Q' K Q) :
    Contiguous Q P := by
  intro A ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := fun n x => ¬ dim (K n) (A n) (ε/2) x
  have he : Vanishes Q' D := by
    apply Metric.tendsto_nhds.mpr
    intro a ha'
    have hδ := half_pos hε
    filter_upwards [hq,ha.eventually_lt_const (mul_pos hδ ha')] with n hn he
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _)]
    have hh := dim_lower (Q' n) (K n) (A n) hδ.le
    rw [hn,← prob_compl] at hh
    exact lt_of_mul_lt_mul_left (hh.trans_lt he) hδ.le
  filter_upwards [hp,(h D he).eventually_lt_const (half_pos hε)] with n hn hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _),← hn]
  exact (dim_upper_prob _ _ _ (half_pos hε).le).trans_lt
    ((add_lt_add_right hm _).trans_eq (add_halves ε))

theorem reverse_channel (h : Contiguous Q' P') (hp : Pushes P' K P)
    (hfloor : ∀ a z : ℝ, 0 < a → 0 < z → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ A : Graph n → Prop, a ≤ prob (Q n) A →
        prob (Q' n) (dim (K n) A δ) ≤ z) :
    Contiguous P Q := by
  intro A ha
  let u := fun n => Real.sqrt (prob (P n) (A n) + 1/((n:ℝ)+1))
  have hu : Tendsto u atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
      exact fun _ => le_add_of_nonneg_right zero_le_one
    have hh := (Tendsto.add ha (h₀.const_div_atTop 1)).sqrt
    rwa [add_zero,Real.sqrt_zero] at hh
  apply Metric.tendsto_nhds.mpr
  intro a ha'
  let D := fun n x => a ≤ prob (Q n) (A n) ∧ dim (K n) (A n) (u n) x
  have he : Vanishes Q' D := by
    apply Metric.tendsto_nhds.mpr
    intro z hz
    obtain ⟨δ,hδ,hh⟩ := hfloor a (z/2) ha' (half_pos hz)
    filter_upwards [hh,hu.eventually_lt_const hδ] with n hn hm
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _)]
    by_cases hc : a ≤ prob (Q n) (A n)
    · apply lt_of_le_of_lt _ (half_lt_self hz)
      apply le_trans _ (hn (A n) hc)
      exact prob_mono _ fun x hx => le_trans hx.2 hm.le
    · unfold prob hit D
      simpa [hc] using hz
  have hD := h D he
  filter_upwards [hp,hu.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hD.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn hn' hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prob_nonneg _ _)]
  by_contra! hc
  have hl := dim_lower (P' n) (K n) (A n) (show 0 ≤ u n from Real.sqrt_nonneg _)
  rw [hn] at hl
  have hd : prob (P' n) (dim (K n) (A n) (u n)) < 1/2 := by
    apply lt_of_le_of_lt _ hh
    exact prob_mono _ fun _ h' => ⟨hc,h'⟩
  have hp₀ := prob_nonneg (P n) (A n)
  have hu' : u n ^ 2 = prob (P n) (A n) + 1/((n:ℝ)+1) := Real.sq_sqrt (by positivity)
  have h₀ : 0 < u n := by unfold u; positivity
  nlinarith only [hu',hl,show 0 < 1/((n:ℝ)+1) by positivity,
    mul_pos h₀ (show 0 < 1-prob (P' n) (dim (K n) (A n) (u n))-u n by linarith)]

end Visibility
