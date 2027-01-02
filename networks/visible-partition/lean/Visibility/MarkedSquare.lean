module
public import Visibility.TwoCentered

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Function
variable {X I A J : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)
  {b c : ℝ} {u v : I → A → ℝ} {g : J → I → A → ℝ}

theorem add_square {x y z : ℝ} (hz : |z| ≤ b) :
    (x+z*y)^2 ≤ 2*x^2 + 2*b^2*y^2 := by
  have hu := mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (hz.trans (le_abs_self _))) (sq_nonneg y)
  linarith only [hu,sq_nonneg (x-z*y)]

omit [Fintype J] in
theorem mark_insert (_hb : 0 ≤ b) (hu : ∀ i a, |u i a| ≤ b)
    (hg : ∀ j i a, |g j i a| ≤ b) {s : Finset J} {j : J} (hj : j ∉ s) (z : J → I) :
    p.expect (fun a => p.expect fun i => marked V P u g (insert j s) (update z j a) i ^ 2) ≤
      2*((b^s.card)^2*(b^4*(Fintype.card A:ℝ)^2 * dependence p V P)) +
      2*b^2*p.expect (fun i => marked V P u g s z i ^ 2) := by
  have h (a) : |P.expect (fun x => g j a (V a x))| ≤ b :=
    abs_expect_le _ fun _ => hg _ _ _
  rw [swap_expect]
  simp_rw [marked_step V P u g hj z]
  apply (expect_mono p fun i => expect_mono p fun a => add_square
    (x := P.expect (fun x => centered V P u i x * centered V P (g j) a x * actualProd V g s z x))
    (y := marked V P u g s z i) (h a)).trans
  simp only [expect_add,expect_const,expect_mul_left]
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (two_centered p V P hu (hg j) (actual_bound V g s hg z)) two_pos.le

theorem marked_square (hb : 0 ≤ b) (hu : ∀ i a, |u i a| ≤ b)
    (hg : ∀ j i a, |g j i a| ≤ b) (s : Finset J) :
    (pi fun _ : J => p).expect (fun z => p.expect (fun i => marked V P u g s z i ^ 2)) ≤
      (4*b^2)^s.card * (b^2*(Fintype.card A:ℝ)^2*dependence p V P) := by
  have hd := dependence_nonneg p V P
  let Q := pi fun _ : J => p
  induction s using Finset.induction_on with
  | empty =>
    simp only [marked_nil,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,expect_const]
    positivity
  | @insert j s hj ih =>
    rw [← average_invariant (fun _ : J => p) j]
    apply (expect_mono Q (mark_insert p V P hb hu hg hj)).trans
    rw [expect_add,expect_const,expect_mul_left,Finset.card_insert_of_notMem hj,pow_succ]
    have hl : (b^s.card)^2 ≤ (4*b^2)^s.card := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg b]) _
    refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
      (show 0 ≤ b^4*(Fintype.card A:ℝ)^2 * dependence p V P by positivity)) two_pos.le)
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    ring

end Pin
end Visibility
