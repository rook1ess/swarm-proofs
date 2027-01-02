module
public import Visibility.PairReduction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SmallCoupling
open Real Function
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    {p : I → FiniteLaw X} {F : Pair I X} {s : Finset I} {b : ℝ}

theorem exp_aux (h : Centered p F) (hb : 0 ≤ b) (hf : Controlled s F b)
    (hc : (s.card:ℝ)*b ≤ 1/4) :
    (pi p).expect (fun x => exp (total s F x)) ≤ exp (s.card*b) := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [total]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_succ] at hc ⊢
    have hc' : (s.card:ℝ)*b ≤ 1/4 := by linarith
    have hv := ih (reduce_centered h i) (reduce_cost p hi hf) hc'
    have he (x) :
        average p i (fun y => exp (total (insert i s) F y)) x ≤
          exp (total s (reduce p F i) x) * exp b := by
      unfold average
      simp only [insert_total h hi,exp_add,expect_mul_left]
      have hh := bounded_exp (p i) _ (star_bound hf.bound hc' i x) (star_zero h s i x)
      apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
      rw [← exp_add,← exp_add,exp_le_exp]
      exact collapse_bound h hb hf.bound hc' i x
    rw [← average_invariant p i]
    apply (expect_mono _ he).trans
    rw [expect_mul_right,add_mul,one_mul,exp_add]
    exact mul_le_mul_of_nonneg_right hv (exp_pos _).le

theorem small_pair (h : Centered p F) (hb : 0 ≤ b)
    (hf : ∀ i j a c, |F i j a c| ≤ b/2) (hc : Fintype.card I * b ≤ 1/8) :
    (pi p).expect (fun x => exp (total Finset.univ F x)) ≤ exp (1/8) := by
  have he : Controlled Finset.univ F b := by
    intro i j a c
    rw [Finset.card_univ]
    linarith [hf i j a c,mul_le_mul_of_nonneg_right hc hb]
  refine (exp_aux h hb he ?_).trans (exp_le_exp.mpr ?_) <;>
    rw [Finset.card_univ] <;> linarith

end SmallCoupling
end Visibility
