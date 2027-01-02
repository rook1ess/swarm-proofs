module
public import Visibility.Model
public import Astra.Concentration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open Function

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

/-- Pair two independent coordinate systems without a measurability assumption. -/
def zipEquiv (I X Y : Type*) : ((I → X) × (I → Y)) ≃ (I → X × Y) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem expect_paired (p : I → FiniteLaw X) (K : I → X → FiniteLaw Y)
    (f : (I → X × Y) → ℝ) :
    (pi fun i => (p i).bind (K i)).expect f =
    (pi p).expect (fun x => (pi fun i => K i (x i)).expect fun y => f (fun i => (x i,y i))) := by
  let Q := fun x : I → X => pi fun i => K i (x i)
  refine Eq.trans ?_ (expect_bind (pi p) Q (fun z => f (zipEquiv I X Y z)))
  symm
  apply Fintype.sum_equiv (zipEquiv I X Y)
  intro z
  simp only [FiniteLaw.bind, pi, Q, zipEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]

theorem pi_output (p : I → FiniteLaw X) (K : I → X → FiniteLaw Y) :
    (pi p).output (fun x => pi fun i => K i (x i)) =
      pi fun i => (p i).output (K i) := by
  apply weights_ext
  intro y
  exact expect_pi_product p (fun i x => (K i x).weight (y i))

theorem expect_iterated (p : I → FiniteLaw X) (K : I → X → FiniteLaw Y) (f : (I → Y) → ℝ) :
    (pi p).expect (fun x => (pi fun i => K i (x i)).expect f) =
      (pi fun i => (p i).output (K i)).expect f := by
  rw [← pi_output, output_expect]

theorem expect_pair (p : FiniteLaw X) (q : FiniteLaw Y) (f : X → Y → ℝ) :
    (p.bind fun _ => q).expect (fun z => f z.1 z.2) = p.expect (fun x => q.expect (f x)) :=
  expect_bind _ _ _

theorem dot_sq (p : FiniteLaw X) (f g : X → ℝ) :
    p.expect (fun x => f x * g x) ^ 2 ≤
      p.expect (fun x => f x ^ 2) * p.expect (fun x => g x ^ 2) :=
  p.expect_mul_sq_le f g

theorem overlap_sq (p : FiniteLaw X) (f g : X → ℝ) :
    (p.expect f * p.expect g)^2 ≤
      (p.expect (fun x => (f x * g x)^2) +
        p.expect (fun x => f x ^ 2) * p.expect (fun x => g x ^ 2)) / 2 := by
  let F := fun z : X × X => (f z.1 * g z.2 + g z.1 * f z.2) / 2
  let P := p.bind fun _ => p
  have hmean : P.expect F = p.expect f * p.expect g := by
    simp only [P,F,expect_bind,expect_div,expect_add,expect_mul_left,expect_mul_right]
    ring
  have h2 : P.expect (fun z => F z^2) =
      (p.expect (fun x => f x ^ 2) * p.expect (fun x => g x ^ 2)
        + p.expect (fun x => f x * g x) ^ 2) / 2 := by
    have he (z : X × X) : F z ^ 2 =
        (f z.1 ^ 2 * g z.2 ^ 2 + g z.1 ^ 2 * f z.2 ^ 2 +
          2 * (f z.1 * g z.1) * (f z.2 * g z.2)) / 4 := by unfold F; ring
    simp only [P, expect_bind, he, expect_div, expect_add, expect_mul_left, expect_mul_right]
    ring
  rw [← hmean]
  apply (P.sq_expect_le_expect_sq F).trans
  rw [h2]
  linarith [p.sq_expect_le_expect_sq (fun x => f x * g x)]

end Visibility
