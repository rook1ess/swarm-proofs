module
public import Mathlib.Analysis.Matrix.Spectrum
public import Visibility.WalkTrace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Matrix
variable {L : Type*} [Fintype L] [DecidableEq L] {A B : Matrix L L ℝ}

def outer (u v : L → ℝ) : Matrix L L ℝ := of fun i j => u i * v j

theorem outer_power (u v : L → ℝ) (k : ℕ) (i j : L) :
    (outer u v ^ (k+1)) i j = (∑ t, u t * v t)^k * (u i*v j) := by
  induction k generalizing i j with
  | zero => simp [outer]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply,pow_succ (∑ t, u t*v t),Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih,outer,Matrix.of_apply]
    ring

theorem outer_trace (u v : L → ℝ) (k : ℕ) :
    (outer u v ^ (k+1)).trace = (∑ i, u i*v i)^(k+1) := by
  rw [Matrix.trace,pow_succ (∑ i, u i*v i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => outer_power _ _ _ _ _

theorem flat_power (h : A*B = 0) (k : ℕ) : A^(k+1)*B = 0 := by
  rw [pow_succ,mul_assoc,h,mul_zero]

theorem split_power (h : A*B = 0) (h' : B*A = 0) (k : ℕ) :
    (A+B)^(k+1) = A^(k+1)+B^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,add_mul,mul_add,mul_add,flat_power h,flat_power h',zero_add,add_zero,
      ← pow_succ,← pow_succ]

theorem interchangeable (A B : Matrix L L ℝ) (k : ℕ) :
    (A*B)^k*A = A*(B*A)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc, mul_assoc A B A, ← mul_assoc,ih, mul_assoc,← pow_succ]

theorem trace_cycle (A B : Matrix L L ℝ) (k : ℕ) :
    ((A*B)^(k+1)).trace = ((B*A)^(k+1)).trace := by
  rw [pow_succ,← mul_assoc,interchangeable,mul_assoc,Matrix.trace_mul_comm,
    mul_assoc,← pow_succ]

end Weighted
end Visibility
