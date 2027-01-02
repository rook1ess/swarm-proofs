module

public import Astra.Secant

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

theorem Λ_lip {x y K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlx : |Real.log x| ≤ K) (hly : |Real.log y| ≤ K) :
    |Λ x - Λ y| ≤ K * |x-y| := by
  have h (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hl : |Real.log u| ≤ K) :
      Λ u - Λ v ≤ K * |u-v| := by
    have he := Binary.Λ_remainder hv hu
    have hd := mul_nonneg hu.le (Λ_nonneg (div_pos hv hu))
    have hm : Real.log u*(u-v) ≤ K*|u-v| := (le_abs_self (Real.log u*(u-v))).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hl (abs_nonneg _))
    unfold Binary.remainder at he
    linarith
  have h' := h y x hy hx hly
  rw [abs_sub_comm y x] at h'
  exact abs_le.mpr ⟨by linarith,h x y hx hy hlx⟩

namespace FiniteLaw
variable {X : Type*} [Fintype X] (p : FiniteLaw X)

theorem expect_interval {a b : ℝ} {f : X → ℝ} (h : ∀ x, f x ∈ Set.Icc a b) :
    p.expect f ∈ Set.Icc a b :=
  ⟨(p.expect_const a).symm.le.trans (p.expect_mono fun x => (h x).1),
    (p.expect_mono fun x => (h x).2).trans_eq (p.expect_const _)⟩

theorem abs_expect_dom {f g : X → ℝ} (h : ∀ x, |f x| ≤ g x) :
    |p.expect f| ≤ p.expect g := by
  apply abs_le.mpr
  constructor
  · rw [← expect_neg]
    exact p.expect_mono fun x => (abs_le.mp (h x)).1
  · exact p.expect_mono fun x => (abs_le.mp (h x)).2

end FiniteLaw
namespace Binary
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
variable {t l h : ℝ} {w : X → I → ℝ} (p : FiniteLaw X)

def slopeCost (l h : ℝ) := (2/l + 2*h) * (2*h^2) + 8*h^2

def score (p : FiniteLaw X) (w : X → I → ℝ) (i : I) :=
  Λ (p.expect (fun x => w x i))

theorem log_cap {x : ℝ} (hl : 0 < l) (hh : 1 ≤ h) (hx : x ∈ Set.Icc (l/2) (2*h)) :
    |Real.log x| ≤ 2/l + 2*h := by
  have hp : 0 < x := (half_pos hl).trans_le hx.1
  have hi : x⁻¹ ≤ 2/l := by
    rw [inv_eq_one_div,div_le_div_iff₀ hp hl]; linarith [hx.1]
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hp],
    by linarith [hx.2,Real.log_le_sub_one_of_pos hp,show 0 < 2/l by positivity]⟩

theorem Λ_cap {x : ℝ} (hh : 1 ≤ h) (hx : x ∈ Set.Ioc 0 (2*h)) : Λ x ≤ 4*h^2 := by
  have hb : |x-1| ≤ 2*h := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact (Λ_upper hx.1).trans ((sq_le_sq.mpr (hb.trans (le_abs_self _))).trans_eq (by ring))

theorem Λ_bias (s : Small t h) (hl : 0 < l) (u : X → ℝ)
    (hw : ∀ x, u x ∈ Set.Icc l h) :
    |Λ (p.expect (fun x => oddsRatio t (u x))) / (1-t) - Λ (p.expect u)| ≤ t*slopeCost l h := by
  let a := p.expect (fun x => oddsRatio t (u x))
  let b := p.expect u
  have hu (x) : u x ∈ Set.Ioc (0:ℝ) h := ⟨hl.trans_le (hw x).1,(hw x).2⟩
  have ha : a ∈ Set.Ioc (0:ℝ) (2*h) := mean_odds p u s hu
  have hb : b ∈ Set.Icc l h := p.expect_interval hw
  have hla : l/2 ≤ a := by
    refine (p.expect_const (l/2)).symm.le.trans (p.expect_mono ?_)
    intro x
    rw [oddsRatio,le_div_iff₀ (by linarith [s.bound (hu x).2])]
    nlinarith [mul_pos (mul_pos s.pos (hu x).1) hl,
      mul_le_mul_of_nonneg_right s.half (hu x).1.le,(hw x).1]
  have h1 : |a-b| ≤ 2*t*h^2 := by
    simpa only [a,b,expect_sub] using p.abs_expect_le (fun x => odds_bias s (hu x).1 (hu x).2)
  have he := Λ_lip ha.1 (hl.trans_le hb.1) (log_cap hl s.top ⟨hla,ha.2⟩)
    (log_cap hl s.top ⟨by linarith [hb.1],by linarith [hb.2,s.top]⟩)
  have hh := s.hpos
  have h2 := he.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 : |Λ a/(1-t) - Λ a| ≤ 8*t*h^2 := by
    rw [show Λ a/(1-t) - Λ a = t*Λ a/(1-t) by
      have ht := sub_pos.mpr s.domain.2; field_simp; ring,
      abs_of_nonneg (div_nonneg (mul_nonneg s.pos.le (Λ_nonneg ha.1)) (sub_pos.mpr s.domain.2).le),
      div_le_iff₀ (sub_pos.mpr s.domain.2)]
    have ht := s.pos
    nlinarith [mul_le_mul_of_nonneg_left (Λ_cap s.top ha) ht.le,
      mul_le_mul_of_nonneg_left s.half (show 0 ≤ t*h^2 by positivity)]
  exact (abs_sub_le _ (Λ a) _).trans ((add_le_add h3 h2).trans_eq (by unfold slopeCost; ring))

end Binary
end Astra
