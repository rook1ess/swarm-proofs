module
public import Visibility.HeldScore
public import Visibility.UniversalList
public import Visibility.DetectAtoms

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout Net ScoreTest Astra.Binary Real

namespace Net

def unit (j : ℕ) := 1 / (2*(j:ℝ)+1)
theorem unit_pos (j : ℕ) : 0 < unit j := by unfold unit; positivity

theorem level_bound {j l : ℕ} (hl : l ≤ 2*j) : l*unit j ∈ Set.Icc (0:ℝ) 1 := by
  unfold unit
  rw [← mul_div_assoc,mul_one]
  have h : (l:ℝ) ≤ 2*j := by exact_mod_cast hl
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem exp_separation {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    exp (-C) * |a-b| ≤ |exp (-a)-exp (-b)| := by
  have hh {s t : ℝ} (hs : s ≤ C) (hst : t ≤ s) :
      exp (-C) * (s-t) ≤ exp (-t)-exp (-s) := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (s-t)) (exp_pos (-s)).le
    rw [← exp_add,show -s+(s-t) = -t by ring] at he
    linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hs)) (sub_nonneg.mpr hst)]
  rcases le_total a b with h|h
  · rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hh hb h).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (exp (-a)) _]
    exact (hh ha h).trans (le_abs_self _)

end Net

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {k j : ℕ} [NeZero k] {s b d : ℝ}

def posn (j : ℕ) (s : ℝ) (h : Mark (Fin k)) (x : Labels k L) (a : L) :=
  Real.exp (-(Net.unit j*s*M.intensity h x a))

theorem posn_unit (j : ℕ) (hs : 0 < s) (h : Mark (Fin k)) (x : Labels k L) (a : L) :
    M.posn j s h x a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (mul_pos (unit_pos j) hs).le (M.intensity_nonneg h x a)))⟩

theorem posn_lip (j : ℕ) (hs : 0 < s) (h : Mark (Fin k)) (x : Labels k L) (a i : L) :
    |M.posn j s h x a - M.posn j s h x i| ≤
      Net.unit j*s*|M.intensity h x a - M.intensity h x i| := by
  have hu := mul_pos (unit_pos j) hs
  have he a := neg_nonpos.mpr (mul_nonneg hu.le (M.intensity_nonneg h x a))
  apply (exp_lip_below (he a) (he i)).trans
  rw [exp_zero,one_mul,neg_sub_neg,abs_sub_comm,← mul_sub,abs_mul,abs_of_pos hu]

theorem posn_apart (hs : 0 < s) (hb : ∀ a c, M.kernel a c ≤ b)
    {h : Mark (Fin k)} {x : Labels k L} (hp : M.Packed (j+1) d h x) :
    Apart (M.posn j s h x) (j+1) (exp (-(Net.unit j*s*b))*(Net.unit j*s*d)) := by
  obtain ⟨a,ha⟩ := hp
  have hu := mul_pos (unit_pos j) hs
  have he i := mul_le_mul_of_nonneg_left (M.intensity_le hb h x (a i)) hu.le
  refine ⟨a,fun i l hil => ?_⟩
  apply le_trans _ (exp_separation (he i) (he l))
  rw [← mul_sub,abs_mul,abs_of_pos hu]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha i l hil) hu.le) (exp_pos _).le

theorem posn_pack (hs : 0 < s) {h : Mark (Fin k)} {x : Labels k L}
    (hp : Apart (M.posn j s h x) (j+1) d) :
    M.Packed (j+1) (d/(Net.unit j*s)) h x := by
  obtain ⟨a,ha⟩ := hp
  exact ⟨a,fun i l hil => (div_le_iff₀' (mul_pos (unit_pos j) hs)).mpr
    ((ha i l hil).trans (M.posn_lip j hs h x _ _))⟩

theorem fresh_moment (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (h : Mark (Fin k)) (x : Labels k L) {l : ℕ} (hl : l ≤ 2*j) :
    |(M.freshLaw s x).expect (fun z => pgf h (l*Net.unit j) z.2) -
      moment M.prior.weight (M.posn j s h x) l| ≤ 2*s^2*b^2/k := by
  change |_ - M.prior.expect (fun a => (M.posn j s h x a)^l)| ≤ _
  rw [freshLaw,expect_bind,← expect_sub]
  apply abs_expect_le
  intro a
  rw [posn,← exp_nat_mul,show (l:ℝ)*(-(Net.unit j*s*M.intensity h x a)) =
    -(l*Net.unit j*s*M.intensity h x a) by ring]
  exact M.star_pgf sm hu h (level_bound hl) a x

end SBM
end Visibility
