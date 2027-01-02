module
public import Visibility.CovarianceControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Function
variable {X I A J : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)
    {b : ℝ} (g : J → I → A → ℝ)

def actualProd (s : Finset J) (z : J → I) (x : X) :=
  ∏ j ∈ s, g j (z j) (V (z j) x)

def meanProd (s : Finset J) (z : J → I) :=
  ∏ j ∈ s, P.expect fun x => g j (z j) (V (z j) x)

def prodGap (s : Finset J) (z : J → I) :=
  |P.expect (actualProd V g s z) - meanProd V P g s z|

omit [Fintype X] [Fintype I] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] in
theorem actual_bound (s : Finset J) (hg : ∀ j i a, |g j i a| ≤ b)
    (z : J → I) (x : X) : |actualProd V g s z x| ≤ b^s.card := by
  rw [actualProd,Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hg _ _ _)).trans_eq
    (Finset.prod_const _)

omit [Fintype J] in
theorem prod_insert (hb : 0 ≤ b) (hg : ∀ j i a, |g j i a| ≤ b)
    {s : Finset J} {j : J} (hj : j ∉ s) (z : J → I) :
    p.expect (fun i => prodGap V P g (insert j s) (update z j i)) ≤
      b*b^s.card*Real.sqrt (defect p V P) + b * prodGap V P g s z := by
  let Z := actualProd V g s z
  let a := fun i x => g j i (V i x)
  have hr (i) : |P.expect (a i)| ≤ b := abs_expect_le _ fun x => hg _ _ _
  have h (i) : prodGap V P g (insert j s) (update z j i) ≤
      |P.covariance (a i) Z| + b * prodGap V P g s z := by
    have hm : meanProd V P g (insert j s) (update z j i) =
        P.expect (a i) * meanProd V P g s z := by
      rw [meanProd,Finset.prod_insert hj,update_self]
      apply congrArg (P.expect (a i) * ·)
      exact Finset.prod_congr rfl fun l hl => by
        rw [update_of_ne (show l ≠ j by rintro rfl; contradiction)]
    have hh : actualProd V g (insert j s) (update z j i) = fun x => a i x * Z x := by
      funext x
      rw [actualProd,Finset.prod_insert hj,update_self]
      apply congrArg (a i x * ·)
      exact Finset.prod_congr rfl fun l hl => by
        rw [update_of_ne (show l ≠ j by rintro rfl; contradiction)]
    rw [prodGap,hm,hh,covariance]
    apply (abs_sub_le _ (P.expect (a i)*P.expect Z) _).trans
    rw [← mul_sub,abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hr _) (abs_nonneg _))
  apply (p.expect_mono h).trans
  rw [expect_add,expect_const]
  exact add_le_add (mean_cov p V P hb (pow_nonneg hb _) (hg j) (actual_bound V g s hg z)) le_rfl

theorem product_control (hb : 0 ≤ b) (hg : ∀ j i a, |g j i a| ≤ b) (s : Finset J) :
    (FiniteLaw.pi (fun _ : J => p)).expect (prodGap V P g s) ≤
      (s.card:ℝ)*b^s.card*Real.sqrt (defect p V P) := by
  let Q := FiniteLaw.pi (fun _ : J => p)
  induction s using Finset.induction_on with
  | empty => unfold prodGap meanProd actualProd; simp [expect_const]
  | @insert j s hj ih =>
    rw [← average_invariant (fun _ : J => p) j]
    apply (Q.expect_mono (fun z => prod_insert p V P g hb hg hj z)).trans
    rw [expect_add,expect_const,expect_mul_left,Finset.card_insert_of_notMem hj,
      pow_succ,Nat.cast_add,Nat.cast_one]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hb)).trans_eq
    ring

theorem pinned_products (hb : 0 ≤ b) (hg : ∀ j i a, |g j i a| ≤ b) (m : ℕ) (s : Finset J) :
    randomPins p V m (fun Q => (FiniteLaw.pi (fun _ : J => p)).expect (prodGap V Q g s)) P ≤
      (s.card:ℝ)*b^s.card*Real.sqrt ((Fintype.card A:ℝ)/Real.sqrt m) := by
  have h := pins_mono p V P m (F := fun Q =>
    (FiniteLaw.pi (fun _ : J => p)).expect (prodGap V Q g s)) (G := fun Q =>
    (s.card:ℝ)*b^s.card*Real.sqrt (defect p V Q)) (fun Q => product_control p V Q g hb hg s)
  rw [pins_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pinned_defect p V P m) (by positivity))

end Pin
end Visibility
