module
public import Visibility.MarkedSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Function
variable {X I A J : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)
  {b c : ℝ} {u v : I → A → ℝ} {g : J → I → A → ℝ}

omit [Fintype A] [DecidableEq A] [Fintype I] [Fintype J] in
theorem gap_step (g : J → I → A → ℝ) {s : Finset J} {j : J} (hj : j ∉ s)
    (z : J → I) (i : I) :
    P.expect (actualProd V g (insert j s) (update z j i)) -
    meanProd V P g (insert j s) (update z j i) =
    marked V P (g j) g s z i + P.expect (fun x => g j i (V i x)) *
      (P.expect (actualProd V g s z) - meanProd V P g s z) := by
  have he : meanProd V P g (insert j s) (update z j i) =
      P.expect (fun x => g j i (V i x)) * meanProd V P g s z := by
    rw [meanProd,Finset.prod_insert hj,update_self,meanProd]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [update_of_ne (show k ≠ j by rintro rfl;exact hj hk)]
  rw [he,marked]
  simp only [centered,sub_mul,expect_sub,expect_mul_left]
  rw [show actualProd V g (insert j s) (update z j i) = _ from funext (prod_update V g hj z i)]
  ring

omit [Fintype A] [DecidableEq A] [Fintype J] in
theorem gap_insert_sq (hg : ∀ j i a, |g j i a| ≤ b) {s : Finset J} {j : J} (hj : j ∉ s)
    (z : J → I) :
    p.expect (fun i => prodGap V P g (insert j s) (update z j i) ^ 2) ≤
      2*p.expect (fun i => marked V P (g j) g s z i ^ 2) + 2*b^2 * prodGap V P g s z ^ 2 := by
  rw [← expect_mul_left,← p.expect_const (2*b^2 * _),← expect_add]
  apply expect_mono
  intro i
  rw [prodGap,prodGap,sq_abs,sq_abs,gap_step V P g hj z i]
  exact add_square (abs_expect_le _ (fun x => hg j i (V i x)))

/-- Averaging the square, rather than the absolute value, retains the
full pairwise covariance-square estimate for any finite product. -/
theorem product_square (hb : 0 ≤ b) (hg : ∀ j i a, |g j i a| ≤ b) (s : Finset J) :
    (pi fun _ : J => p).expect (fun z => prodGap V P g s z ^ 2) ≤
      (4*b^2)^s.card * ((Fintype.card A:ℝ)^2*dependence p V P) := by
  have hd := dependence_nonneg p V P
  induction s using Finset.induction_on with
  | empty =>
    unfold prodGap meanProd actualProd
    simp only [Finset.prod_empty,expect_const,sub_self,abs_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  | @insert j s hj ih =>
    rw [← average_invariant (fun _ : J => p) j]
    apply (expect_mono _ (gap_insert_sq p V P hg hj)).trans
    rw [expect_add,expect_mul_left,expect_mul_left,Finset.card_insert_of_notMem hj,pow_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left (marked_square p V P hb (hg j) hg s) two_pos.le)
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    ring

theorem pinned_product_square (hb : 0 ≤ b) (hg : ∀ j i a, |g j i a| ≤ b) (m : ℕ) (s : Finset J) :
    randomPins p V m (fun Q => (pi fun _ : J => p).expect
      (fun z => prodGap V Q g s z ^ 2)) P ≤ (4*b^2)^s.card * ((Fintype.card A:ℝ)^2/m) := by
  have hh := pins_mono p V P m (F := fun Q => (pi fun _ : J => p).expect
    (fun z => prodGap V Q g s z ^ 2)) (G := fun Q =>
      (4*b^2)^s.card * ((Fintype.card A:ℝ)^2*dependence p V Q))
      (fun Q => product_square p V Q hb hg s)
  rw [pins_mul,pins_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pinning_bound p V P m) (sq_nonneg _)).trans_eq
      (by rw [mul_one_div])) (by positivity))

end Pin
end Visibility
