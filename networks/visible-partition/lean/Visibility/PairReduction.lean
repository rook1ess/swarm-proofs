module
public import Visibility.CenteredPair

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SmallCoupling
open Real Function
variable {I X : Type*} [DecidableEq I] [Fintype X]
    {p : I → FiniteLaw X} {F : Pair I X} {i : I} {s : Finset I} {b : ℝ}

theorem bounded_exp (P : FiniteLaw X) (g : X → ℝ) (hg : ∀ y, |g y| ≤ 1) (h : P.expect g = 0) :
    P.expect (fun y => exp (g y)) ≤ exp (P.expect (fun y => g y ^ 2)) := by
  have he (y) : exp (g y) ≤ g y ^ 2 + 1 + g y := by
    have hh := abs_exp_sub_one_sub_id_le (hg y)
    linarith [(abs_le.mp hh).2]
  apply (P.expect_mono he).trans
  rw [expect_add,expect_add,expect_const,h,add_zero]
  exact add_one_le_exp _

omit [DecidableEq I] [Fintype X] in
theorem star_bound (h : ∀ j k a c, |F j k a c| ≤ b)
    (hc : (s.card:ℝ)*b ≤ 1/4) (i : I) (x : I → X) (a : X) :
    |starSum s F i x a| ≤ 1 := by
  rw [starSum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := (Finset.abs_sum_le_sum_abs (fun j => F j i (x j) a) s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun j _ => h j i (x j) a)
  rw [nsmul_eq_mul] at hh
  linarith

theorem collapse_bound (h : Centered p F) (hb : 0 ≤ b)
    (hf : ∀ j k a c, |F j k a c| ≤ b) (hc : (s.card:ℝ)*b ≤ 1/4)
    (i : I) (x : I → X) :
    total s F x + (p i).expect (fun u => starSum s F i x u ^ 2) ≤
      total s (reduce p F i) x + b := by
  let K := fun j k => 4 * (p i).expect (fun u => F j i (x j) u * F k i (x k) u)
  have he : (p i).expect (fun u => starSum s F i x u ^ 2) = ∑ j ∈ s, ∑ k ∈ s, K j k := by
    simp only [K,starSum,sq,Finset.sum_mul,Finset.mul_sum,expect_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← expect_mul_left]
    exact expect_congr _ fun _ => by ring
  have hh (j k : I) : F j k (x j) (x k) + K j k =
      reduce p F i j k (x j) (x k) + (if j = k then K j j else 0) := by
    by_cases h' : j = k
    · subst k; simp [reduce,h.diag]
    simp [reduce,h',K]
  have hd (j) : K j j ≤ 4*b^2 := by
    unfold K
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ ((p i).expect_const _).le
    apply expect_mono
    intro u
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _ _ _) _
  rw [he]
  unfold total
  simp only [← Finset.sum_add_distrib,hh]
  simp only [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  have hl : ∑ j ∈ s, K j j ≤ b := by
    apply (Finset.sum_le_card_nsmul _ _ _ fun j _ => hd j).trans
    rw [nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hc hb]
  apply le_trans _ hl
  exact Finset.sum_le_sum fun j hj => by simp [hj]

end SmallCoupling
end Visibility
