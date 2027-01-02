module
public import Visibility.PinConcentration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X Y A I : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype I]
    (P : FiniteLaw X) (K : X → FiniteLaw Y) (R : X → FiniteLaw A)

def condition (F : Eval X) : Eval X :=
  fun Q => (Q.output K).expect fun y => F (Q.posterior K y)

theorem path_weight (y : Y) (a : A) :
    (P.output K).weight y * ((P.posterior K y).output R).weight a =
      P.expect (fun x => (K x).weight y * (R x).weight a) := by
  change (P.output K).weight y * (P.posterior K y).expect (fun x => (R x).weight a) = _
  simp only [expect,Finset.mul_sum,← mul_assoc,bayes]

theorem path_swap (y : Y) (a : A) :
    (P.output K).weight y * ((P.posterior K y).output R).weight a =
    (P.output R).weight a * ((P.posterior R a).output K).weight y := by
  rw [path_weight,path_weight]
  exact expect_congr _ fun _ => mul_comm _ _

theorem path_joint (y : Y) (a : A) (x : X) :
    (P.output K).weight y * ((P.posterior K y).output R).weight a *
      ((P.posterior K y).posterior R a).weight x =
    P.weight x * (K x).weight y * (R x).weight a := by
  rw [mul_assoc,bayes,← mul_assoc,bayes]

theorem same_given (y : Y) (a : A)
    (h : (P.output K).weight y * ((P.posterior K y).output R).weight a ≠ 0) :
    (P.posterior K y).posterior R a = (P.posterior R a).posterior K y := by
  have he (x : X) : ((P.posterior K y).posterior R a).weight x =
      ((P.posterior R a).posterior K y).weight x := by
    apply mul_left_cancel₀ h
    rw [path_joint,path_swap,path_joint]
    ring
  have ext {u v : FiniteLaw X} (e : u.weight = v.weight) : u = v := by
    cases u; cases v; cases e; rfl
  exact ext (funext he)

theorem condition_comm (F : Eval X) :
    condition K (condition R F) P = condition R (condition K F) P := by
  simp only [condition,expect,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (P.output K).weight y * ((P.posterior K y).output R).weight a = 0
  · rw [← path_swap P K R y a,h,zero_mul,zero_mul]
  rw [same_given P K R _ _ h,path_swap P K R y a]

variable [DecidableEq A] (p : FiniteLaw I) (V : I → X → A)

theorem condition_next (F : Eval X) :
    condition K (next p V F) P = next p V (condition K F) P := by
  change (P.output K).expect (fun y => p.expect fun i =>
    condition (reveal (V i)) F (P.posterior K y)) = _
  rw [swap_expect]
  exact expect_congr _ fun i => condition_comm P K (reveal (V i)) F

theorem condition_steps (m : ℕ) (F : Eval X) :
    condition K (steps p V m F) P = steps p V m (condition K F) P := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [succ,succ,condition_next]
    exact expect_congr _ fun _ => expect_congr _ fun _ => ih _

theorem condition_pins (m : ℕ) (F : Eval X) :
    condition K (randomPins p V m F) P = randomPins p V m (condition K F) P := by
  change (P.output K).expect (fun y => (∑ k ∈ Finset.range m, steps p V k F (P.posterior K y)) / m) = _
  rw [expect_div,expect_sum]
  exact congrArg (· / (m:ℝ)) (Finset.sum_congr rfl fun k _ => condition_steps P K p V k F)

end Pin
end Visibility
