module
public import Visibility.OrderedEquality

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace GraphKL
open Astra.Binary

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    {s t b d : ℝ} {w : X → I → ℝ} (p : FiniteLaw X)

def payoff (w : X → I → ℝ) (f : X → ℝ) (t : ℝ) :=
  (obsLaw p w t).expect fun g => Λ ((post p w t g).expect f)

theorem payoff_formula (f : X → ℝ) (hw : ∀ x, Valid (w x) t) :
    payoff p w f t = kl (lift p w f t) (mass p w t) := by
  simp only [payoff,post_ratio p f hw]
  rfl

theorem payoff_mono {f : X → ℝ} (hf : ∀ x, 0 < f x) (hs : 0 < s) (hst : s ≤ t)
    (hw : ∀ x, Valid (w x) t) : payoff p w f s ≤ payoff p w f t := by
  have hv := fun {u} (hu : u ∈ Set.Icc s t) => valid_interval hs (hs.trans_le hst) hw hu
  have hp {u} (hu : u ∈ Set.Icc s t) (g) : 0 < lift p w f u g :=
    p.expect_pos fun x => mul_pos (hf x) (trial_pos (hv hu x) _)
  rw [payoff_formula p f (hv (Set.left_mem_Icc.mpr hst)),payoff_formula p f hw]
  apply Binary.slope_mono (f := fun r => kl (lift p w f r) (mass p w r))
    (df := fun r => dissipation Λ Real.log (mass p w r) (lift p w f r) r) hst
    (fun r hr => deriv_kl (lift_evolves p f (hs.trans_le hr.1) (hv hr))
      (mass_evolves p (hs.trans_le hr.1) (hv hr)) (hp hr) (mass_pos p (hv hr)))
  intro r hr
  have h := Set.Ioo_subset_Icc_self hr
  apply div_nonneg _ (hs.trans hr.1).le
  apply Finset.sum_nonneg
  intro g _
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_rfl
  · apply mul_nonneg (mass_pos p (hv h) _).le
    rw [Λ_remainder (div_pos (hp h _) (mass_pos p (hv h) _))
      (div_pos (hp h _) (mass_pos p (hv h) _))]
    exact mul_nonneg (div_pos (hp h _) (mass_pos p (hv h) _)).le
      (Λ_nonneg (div_pos (div_pos (hp h _) (mass_pos p (hv h) _))
        (div_pos (hp h _) (mass_pos p (hv h) _))))

def width (d b : ℝ) := 2/d + 2*b

theorem width_pos (hd : 0 < d) (hb : 0 < b) : 0 < width d b := by unfold width; positivity

theorem log_bound (hd : 0 < d) (hb : 1 ≤ b) {x : ℝ} (h : x ∈ Set.Icc (d/2) (2*b)) :
    |Real.log x| ≤ width d b := by
  have hp := (half_pos hd).trans_le h.1
  have hi : x⁻¹ ≤ 2/d := by
    rw [inv_eq_one_div,div_le_div_iff₀ hp hd]
    linarith [h.1]
  unfold width
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hp],
    by linarith [h.2,Real.log_le_sub_one_of_pos hp,show 0 < 2/d by positivity]⟩

theorem lambda_range (hd : 0 < d) (hb : 1 ≤ b) {x : ℝ} (h : x ∈ Set.Icc (d/2) (2*b)) :
    |Λ x| ≤ (2*b+1)^2 := by
  have hp := (half_pos hd).trans_le h.1
  rw [abs_of_nonneg (Λ_nonneg hp)]
  exact (Λ_upper hp).trans (sq_le_sq.mpr ((abs_le.mpr
    ⟨by linarith,by linarith [h.2]⟩).trans (le_abs_self _)))

theorem lambda_lip (hd : 0 < d) (hb : 1 ≤ b) {x y : ℝ}
    (hx : x ∈ Set.Icc (d/2) (2*b)) (hy : y ∈ Set.Icc (d/2) (2*b)) :
    |Λ x - Λ y| ≤ width d b * |x-y| := by
  have he {u v : ℝ} (hu : u ∈ Set.Icc (d/2) (2*b)) (hv : v ∈ Set.Icc (d/2) (2*b)) :
      Λ u - Λ v ≤ width d b * |u-v| := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (log_bound hd hb hu) (abs_nonneg _))
    rw [← abs_mul]
    apply le_trans _ (le_abs_self _)
    linarith [(strict_log ((half_pos hd).trans_le hv.1) ((half_pos hd).trans_le hu.1)).1]
  exact abs_sub_le_iff.mpr ⟨he hx hy,by rw [abs_sub_comm];exact he hy hx⟩

omit [Fintype I] [DecidableEq I] in
theorem mean_range {g : X → ℝ} (hd : 0 < d) (hb : 1 ≤ b) (h : ∀ x, g x ∈ Set.Icc d b) :
    p.expect g ∈ Set.Icc (d/2) (2*b) :=
  ⟨(p.expect_const _).symm.le.trans (expect_mono _ fun x => (half_lt_self hd).le.trans (h x).1),
    (expect_mono _ fun x => (h x).2.trans (by linarith : b ≤ 2*b)).trans_eq (p.expect_const _)⟩

omit [Fintype I] [DecidableEq I] in
theorem odds_range {g : X → ℝ} (hd : 0 < d) (sm : Small t b) (h : ∀ x, g x ∈ Set.Icc d b) :
    p.expect (fun x => oddsRatio t (g x)) ∈ Set.Icc (d/2) (2*b) := by
  have hu (x) : g x ∈ Set.Ioc (0:ℝ) b := ⟨hd.trans_le (h x).1,(h x).2⟩
  refine ⟨(p.expect_const _).symm.le.trans (expect_mono _ fun x => ?_), (mean_odds p g sm hu).2⟩
  have hh : 0 < 1 - t * g x := by linarith [sm.bound (h x).2]
  rw [oddsRatio,le_div_iff₀ hh]
  nlinarith [mul_le_mul_of_nonneg_left (h x).1 (sub_pos.mpr sm.domain.2).le,
    sm.half,mul_nonneg hd.le (mul_pos sm.pos (hu x).1).le]

end GraphKL
end Visibility
