module
public import Visibility.EdgeCopies
public import Visibility.SpinWick

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature

section
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

def splitPairs (I A B : Type*) : (I → A × B) ≃ ((I → A) × (I → B)) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun z := fun i => (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pi_bind (p : I → FiniteLaw A) (q : I → A → FiniteLaw B)
    (f : (I → A × B) → ℝ) :
    (pi (fun i => (p i).bind (q i))).expect f =
    (pi p).expect (fun x => (pi fun i => q i (x i)).expect (fun y => f (fun i => (x i,y i)))) := by
  let P := pi p
  let Q := fun x : I → A => pi fun i => q i (x i)
  let F := fun z : (I → A) × (I → B) => f fun i => (z.1 i,z.2 i)
  change _ = P.expect (fun x => (Q x).expect (fun y => F (x,y)))
  rw [← expect_bind]
  apply Fintype.sum_equiv (splitPairs I A B)
  intro z
  simp only [splitPairs,Equiv.coe_fn_mk,P,Q,F,FiniteLaw.pi,FiniteLaw.bind,Finset.prod_mul_distrib]

end

variable {n m : ℕ} {a b : ℝ}

def spinFactor (a : ℝ) (r : Fin n → ℝ) (g : Graph n) :=
  (pi fun i => ternary (r i)).expect
    (fun x => edgesProd g fun i j => signal a (x i) (x j))

theorem spin_nonneg (ha : a ∈ Set.Ico (0:ℝ) 1) (r : Fin n → ℝ) (g : Graph n) :
    0 ≤ spinFactor a r g :=
  expect_nonneg _ fun _ => Finset.prod_nonneg (fun _ _ => (signal_pos ha _ _).le)

theorem spin_cross (a b : ℝ) (r s : Fin n → ℝ) (g : Graph n) :
    spinFactor a r g * spinFactor b s g =
      (population r s).expect (fun p => edgesProd g (fun i j => edgePair a b (p i) (p j))) := by
  simp only [population,twins,pi_bind,edgesProd,edgePair,Finset.prod_mul_distrib,
    expect_mul_left,expect_mul_right,spinFactor]

theorem factor_encode (a b : ℝ) (r s : Fin n → ℝ) (p : Copies n m) :
    spinFactor a r p.1.val * spinFactor b s p.1.val = crossFactor a b r s (encode p) := by
  rw [spin_cross]
  apply expect_congr
  intro x
  exact (product_encode p (K := fun i j => edgePair a b (x i) (x j))
    (by intro i j;rw [edgePair,edgePair,signal_symm a,signal_symm b])).symm

theorem cross_nonneg (ha : a ∈ Set.Ico (0:ℝ) 1) (hb : b ∈ Set.Ico (0:ℝ) 1)
    (r s : Fin n → ℝ) (x : Ends n m) : 0 ≤ crossFactor a b r s x :=
  expect_nonneg _ fun _ => Finset.prod_nonneg (fun _ _ =>
    mul_nonneg (signal_pos ha _ _).le (signal_pos hb _ _).le)

end Listing
end Visibility
