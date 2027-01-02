module
public import Visibility.Recovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

def reveal (v : X → A) (x : X) : FiniteLaw A where
  weight a := if v x = a then 1 else 0
  nonneg a := by split <;> simp
  total := by simp

def indic (v : X → A) (a : A) (x : X) : ℝ := if v x = a then 1 else 0

variable (P : FiniteLaw X) (v : X → A)

def marginal := P.output (reveal v)
def given (a : A) := P.posterior (reveal v) a

theorem marginal_eval (g : A → ℝ) : (marginal P v).expect g = P.expect (fun x => g (v x)) := by
  rw [marginal,output_expect]
  apply expect_congr
  intro x
  simp [reveal,expect]

theorem weight (a : A) : (marginal P v).weight a = P.expect (indic v a) := rfl

omit [DecidableEq A] in
theorem weight_le (Q : FiniteLaw A) (a : A) : Q.weight a ≤ 1 := by
  rw [← Q.total]
  exact Finset.single_le_sum (f := Q.weight) (fun i _ => Q.nonneg i) (Finset.mem_univ _)

theorem given_mean (a : A) (g : X → ℝ) :
    (marginal P v).weight a * (given P v a).expect g =
      P.expect (fun x => indic v a x * g x) := by
  simp only [expect,Finset.mul_sum,← mul_assoc,given,marginal,bayes]
  rfl

theorem tower (g : X → ℝ) :
    (marginal P v).expect (fun a => (given P v a).expect g) = P.expect g := by
  simp only [expect,Finset.mul_sum,← mul_assoc,marginal,given,bayes]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← Finset.mul_sum,total,mul_one]

theorem split_gain (g : X → ℝ) :
    (marginal P v).expect (fun a => ((given P v a).expect g)^2) - (P.expect g)^2 =
      (marginal P v).expect (fun a => ((given P v a).expect g - P.expect g)^2) := by
  simp only [sub_sq,expect_add,expect_sub,expect_mul_right,expect_mul_left,tower,expect_const]
  ring

theorem cov_formula (a : A) (g : X → ℝ) :
    P.covariance (indic v a) g =
      (marginal P v).weight a * ((given P v a).expect g - P.expect g) := by
  rw [covariance,mul_sub,given_mean,weight]

theorem cov_bound (g : X → ℝ) :
    (∑ a, P.covariance (indic v a) g ^ 2) ≤
      (marginal P v).expect (fun a => ((given P v a).expect g)^2) - (P.expect g)^2 := by
  rw [split_gain]
  apply Finset.sum_le_sum
  intro a _
  rw [cov_formula,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_of_le_one (marginal P v |>.nonneg a) (weight_le _ _) (by norm_num)

variable [Fintype I] (p : FiniteLaw I) (V : I → X → A)

abbrev Eval (X : Type*) [Fintype X] := FiniteLaw X → ℝ

def next (F : Eval X) : Eval X :=
  fun Q => p.expect fun i => (marginal Q (V i)).expect fun a => F (given Q (V i) a)

def steps (k : ℕ) (F : Eval X) : Eval X := (next p V)^[k] F

theorem succ (k : ℕ) (F : Eval X) :
    steps p V (k+1) F = next p V (steps p V k F) := Function.iterate_succ_apply' _ _ _

theorem last (k : ℕ) (F : Eval X) :
    steps p V (k+1) F = steps p V k (next p V F) := Function.iterate_succ_apply _ _ _

variable {F G : Eval X}

theorem step_le (h : F ≤ G) (k : ℕ) : steps p V k F ≤ steps p V k G := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [succ,succ]
    exact fun _ => expect_mono _ fun _ => expect_mono _ fun _ => ih _

theorem step_const (c : ℝ) (k : ℕ) : steps p V k (fun _ => c) = fun _ => c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [succ,ih]; funext Q; simp [next,expect_const]

theorem step_sub (F G : Eval X) (k : ℕ) :
    steps p V k (fun Q => F Q - G Q) = fun Q => steps p V k F Q - steps p V k G Q := by
  induction k with
  | zero => rfl
  | succ k ih => funext Q; simp only [succ,ih,next,expect_sub]

theorem step_tower (g : X → ℝ) (k : ℕ) :
    steps p V k (fun Q => Q.expect g) = fun Q => Q.expect g := by
  induction k with
  | zero => rfl
  | succ k ih => funext Q; simp only [succ,ih,next,tower,expect_const]

end Pin
end Visibility
