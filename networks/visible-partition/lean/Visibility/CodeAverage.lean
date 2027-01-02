module
public import Visibility.CodeFamily

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
variable {X : Type*} [Fintype X] (Q : FiniteLaw X) {f : Code → X → ℝ}
    {B D : ℝ} {k : ℕ} {x : Code}

def dot (a b : X → ℝ) := Q.expect fun i => a i*b i

theorem dot_swap (a b : X → ℝ) : dot Q a b = dot Q b a := expect_congr _ fun _ => mul_comm _ _

def withinHull (f : Code → X → ℝ) (k : ℕ) (x : Code) (g : X → ℝ) :=
  ∀ (a : X → ℝ) (C : ℝ), (∀ y ∈ cylinder k x, dot Q (f y) a ≤ C) → dot Q g a ≤ C

def combine (g : Digit → X → ℝ) (i : X) := (∑ d, g d i) / 16

theorem dot_combine (g : Digit → X → ℝ) (a : X → ℝ) :
    dot Q (combine g) a = (∑ d, dot Q (g d) a) / 16 := by
  simp only [dot,combine,div_mul_eq_mul_div,Finset.sum_mul,expect_div,expect_fintype_sum]

theorem combine_hull {g : Digit → X → ℝ}
    (hg : ∀ d, withinHull Q f (k+1) (subcode k x d) (g d)) :
    withinHull Q f k x (combine g) := by
  intro a C hc
  rw [dot_combine,div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
  have hh (d) : dot Q (g d) a ≤ C := hg d a C fun y hy => hc y (sub_child hy).1
  apply (Finset.sum_le_card_nsmul _ _ _ fun d _ => hh d).trans_eq
  rw [Finset.card_univ,digit_card,nsmul_eq_mul,mul_comm]
  norm_num

theorem hull_cross {g : Digit → X → ℝ}
    (h : ∀ y z, diverge y z k → dot Q (f y) (f z) ≤ B)
    (hg : ∀ d, withinHull Q f (k+1) (subcode k x d) (g d))
    {d e : Digit} (hne : d ≠ e) : dot Q (g d) (g e) ≤ B := by
  apply hg d
  intro y hy
  rw [dot_swap]
  apply hg e
  intro z hz
  rw [dot_swap]
  exact h y z (child_diff hne hy hz)

theorem combine_bound (hB : 0 ≤ B) (g : Digit → X → ℝ) (hd : ∀ d, dot Q (g d) (g d) ≤ D)
    (hc : ∀ d e, d ≠ e → dot Q (g d) (g e) ≤ B) :
    dot Q (combine g) (combine g) ≤ B + D/16 := by
  have he (d e) : dot Q (g e) (g d) ≤ B + (if e = d then D else 0) := by
    by_cases h : e = d
    · subst e
      rw [ite_eq_left rfl]
      exact le_add_of_nonneg_of_le hB (hd d)
    rw [ite_eq_right h,add_zero]
    exact hc e d h
  have hh (d) : dot Q (g d) (combine g) ≤ B + D/16 := by
    rw [dot_swap,dot_combine]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun e _ => he d e))
      (by norm_num : (0:ℝ) ≤ 16)).trans_eq
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,digit_card,
      nsmul_eq_mul,Fintype.sum_ite_eq']
    push_cast
    ring
  rw [dot_combine]
  apply (div_le_div_of_nonneg_right (Finset.sum_le_card_nsmul _ _ _ fun d _ => hh d)
    (by norm_num : (0:ℝ) ≤ 16)).trans_eq
  rw [Finset.card_univ,digit_card,nsmul_eq_mul]
  push_cast
  ring

end NoFinest
end Visibility
