module
public import Visibility.JacobiStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Matrix Real
variable {N : ℕ}

theorem commute_column (i : Idx N) (hi : i.val < N) (k : ℕ) :
    (lower N * jacobi N ^ (k+1)) i 0 =
    (jacobi N * (lower N * jacobi N ^ k)) i 0 + (jacobi N^k) i 0 := by
  rw [pow_succ',← mul_assoc,← mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  simp_rw [commute i _ hi,add_mul,Finset.sum_add_distrib]
  rw [← Matrix.mul_apply,← Matrix.mul_apply,one_mul]

theorem lower_moment (k : ℕ) (i : Idx N) (hi : i.val + (k+1) ≤ N) :
    (lower N * jacobi N ^ (k+1)) i 0 = ((k:ℝ)+1) * (jacobi N^k) i 0 := by
  induction k generalizing i with
  | zero =>
    rw [commute_column i (by omega),pow_zero,mul_one,Matrix.mul_apply]
    simp [lower_zero]
  | succ k ih =>
    rw [commute_column i (by omega),Matrix.mul_apply]
    have he (j : Idx N) : jacobi N i j * (lower N * jacobi N ^ (k+1)) j 0 =
        ((k:ℝ)+1)*(jacobi N i j * (jacobi N^k) j 0) := by
      by_cases hj : i.val+1 < j.val
      · simp [outside i j hj]
      rw [ih j (by omega)]
      ring
    simp_rw [he,← Finset.mul_sum,← Matrix.mul_apply]
    rw [← pow_succ',Nat.cast_succ]
    ring

theorem first (N : ℕ) : jacobi N 0 0 = 0 := by rw [row_zero,lower_zero]

theorem recurrence (k : ℕ) (hk : k+1 ≤ N) :
    (jacobi N ^ (k+2)) 0 0 = ((k:ℝ)+1)*(jacobi N^k) 0 0 := by
  have h := lower_moment k (0 : Idx N) (by simpa using hk)
  rw [pow_succ',Matrix.mul_apply]
  simp_rw [row_zero]
  exact h

end Quadrature
end Visibility
