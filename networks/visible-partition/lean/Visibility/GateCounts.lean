module
public import Visibility.UniformGates

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval X)

theorem next_value (k : ℕ) :
    values P W V F (k+1) = values P W V (condition V.kernel F) k := by
  rw [values,← (MarkFlow.advance W V k).condition_eq,Side.append_condition]
  rfl

theorem joint_value (m k : ℕ) :
    values P (later W V m) V F k = values P W V F (m+k) := by
  induction k generalizing F with
  | zero => rw [first_value,Nat.add_zero];rfl
  | succ k ih => rw [next_value,ih,Nat.add_succ,next_value P W]

theorem gate_advance (k : ℕ) :
    values P W (gate V hp) F (k+1) =
      p*values P W (gate V hp) (condition V.kernel F) k +
      (1-p)*values P W (gate V hp) F k := by
  rw [next_value,values,condition]
  simp only [gate_condition,expect_add,expect_mul_left]
  rfl

theorem binomial_law [DecidableEq I] (s : Finset I) :
    values P W (gate V hp) F s.card =
      (coins (fun _ : I => p)).expect (fun x => values P W V F (tally s x)) := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [tally,first_value]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,gate_advance,ih,ih,
      tally_insert hi (Set.Ioo_subset_Icc_self hp)]
    simp only [DegreeTest.advance,next_value,expect_add,expect_mul_left]

def activated (p : ℝ) (m : ℕ) :=
  (coins (fun _ : Fin m => p)).expect (fun x => values P W V F (tally Finset.univ x))

theorem activated_eq (m : ℕ) : values P W (gate V hp) F m = activated P W V F p m := by
  simpa only [Finset.card_univ,Fintype.card_fin,activated] using
    binomial_law P W V hp F (Finset.univ : Finset (Fin m))

theorem activated_approx (h : ∀ Q, |F Q| ≤ B) (hB : 0 ≤ B)
    (hP : p ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    |activated P W V F p m - poissonAverage (values P W V F) (m*p)| ≤
      9*B*exp (m*p)*(m*p^2) := by
  have hu : DegreeTest.Growth (values P W V F) B := fun k =>
    (abs_expect_le _ fun _ => h _).trans
      (le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num)))
  simpa only [activated,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    bernoulli_sum (p := fun _ : Fin m => p) (fun _ => hP) hu Finset.univ

end MarkFlow
end Visibility
