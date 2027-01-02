module
public import Visibility.Products
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SmallCoupling
open Function Real
variable {I X : Type*} [DecidableEq I] [Fintype X]

abbrev Pair (I X : Type*) := I → I → X → X → ℝ

structure Centered (p : I → FiniteLaw X) (F : Pair I X) : Prop where
  swap : ∀ i j x y, F i j x y = F j i y x
  diag : ∀ i x y, F i i x y = 0
  zero : ∀ i j x, (p j).expect (F i j x) = 0

def total (s : Finset I) (F : Pair I X) (x : I → X) :=
  ∑ i ∈ s, ∑ j ∈ s, F i j (x i) (x j)

def starSum (s : Finset I) (F : Pair I X) (i : I) (x : I → X) (u : X) :=
  2 * ∑ j ∈ s, F j i (x j) u

def reduce (p : I → FiniteLaw X) (F : Pair I X) (i j k : I) (a b : X) :=
  if j = k then 0 else F j k a b + 4 * (p i).expect (fun u => F j i a u * F k i b u)

variable {p : I → FiniteLaw X} {F : Pair I X} {i : I} {s : Finset I} {b : ℝ}

omit [Fintype X] in
theorem update_total (hi : i ∉ s) (F : Pair I X) (x : I → X) (a : X) :
    total s F (update x i a) = total s F x := by
  unfold total
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)),
    update_of_ne (show k ≠ i from fun h => hi (h ▸ hk))]

theorem insert_total (h : Centered p F) (hi : i ∉ s) (x : I → X) (a : X) :
    total (insert i s) F (update x i a) = total s F x + starSum s F i x a := by
  let y := update x i a
  have he : total (insert i s) F y = total s F y + 2*(∑ j ∈ s, F j i (y j) (y i)) := by
    simp only [total,Finset.sum_insert hi,h.diag,zero_add,Finset.sum_add_distrib]
    have hh : (∑ j ∈ s, F i j (y i) (y j)) = ∑ j ∈ s, F j i (y j) (y i) :=
      Finset.sum_congr rfl fun _ _ => h.swap _ _ _ _
    rw [hh]
    ring
  rw [he]
  unfold y
  rw [update_total hi,starSum,update_self]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by
    rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

omit [DecidableEq I] in
theorem star_zero (h : Centered p F) (s : Finset I) (i : I) (x : I → X) :
    (p i).expect (starSum s F i x) = 0 := by
  unfold starSum
  rw [expect_mul_left,expect_sum]
  simp only [h.zero,Finset.sum_const_zero,mul_zero]

theorem reduce_centered (h : Centered p F) (i : I) :
    Centered p (reduce p F i) := by
  constructor
  · intro j k a c
    by_cases he : j = k
    · subst k; simp [reduce]
    simp only [reduce,ite_eq_right he,ite_eq_right (Ne.symm he),h.swap j k a c]
    exact congrArg (_ + 4 * ·) (expect_congr _ fun _ => mul_comm _ _)
  · intro j a c
    simp [reduce]
  · intro j k a
    by_cases he : j = k
    · unfold reduce; simp [he]
    unfold reduce
    simp only [ite_eq_right he,expect_add,expect_mul_left,h.zero,zero_add]
    rw [swap_expect]
    simp_rw [h.swap k i]
    simp only [expect_mul_left,h.zero,mul_zero,expect_const]

def Controlled (s : Finset I) (F : Pair I X) (b : ℝ) :=
  ∀ j k a c, |F j k a c| + 4*(s.card:ℝ)*b^2 ≤ b

omit [DecidableEq I] [Fintype X] in
theorem Controlled.bound (h : Controlled s F b) (j k : I) (a c : X) :
    |F j k a c| ≤ b := (le_add_of_nonneg_right (by positivity)).trans (h j k a c)

theorem reduce_cost (p : I → FiniteLaw X) (hi : i ∉ s) (h : Controlled (insert i s) F b) :
    Controlled s (reduce p F i) b := by
  intro j k a c
  have hh := h j k a c
  rw [Finset.card_insert_of_notMem hi,Nat.cast_succ] at hh
  by_cases he : j = k
  · rw [reduce,ite_eq_left he,abs_zero]
    linarith [abs_nonneg (F j k a c),sq_nonneg b]
  have hm : |(p i).expect (fun u => F j i a u * F k i c u)| ≤ b^2 := by
    apply abs_expect_le
    intro u
    rw [abs_mul,sq]
    exact mul_le_mul (h.bound _ _ _ _) (h.bound _ _ _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (h.bound j i a u))
  rw [reduce,ite_eq_right he]
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

end SmallCoupling
end Visibility
