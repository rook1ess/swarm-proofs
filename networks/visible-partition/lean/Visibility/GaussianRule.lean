module
public import Visibility.JacobiMoment
public import Visibility.ComplexMean
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Matrix Unitary
variable {N : ℕ}

def vector (N : ℕ) : Matrix (Idx N) (Idx N) ℝ := (symmetric N).eigenvectorUnitary
def node (N : ℕ) := (symmetric N).eigenvalues
def weight (N : ℕ) (i : Idx N) := vector N 0 i ^ 2

theorem spectral_power (N k : ℕ) :
    jacobi N ^ k = vector N * diagonal (fun i => node N i ^ k) * (vector N)ᵀ := by
  have h := congrArg (fun A : Matrix (Idx N) (Idx N) ℝ => A^k) (symmetric N).spectral_theorem
  rw [← map_pow,conjStarAlgAut_apply,diagonal_pow] at h
  simp only [RCLike.ofReal_real_eq_id,Function.id_comp,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem spectral_sum (N k : ℕ) :
    (jacobi N ^ k) 0 0 = ∑ i, weight N i * node N i ^ k := by
  rw [spectral_power,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,weight]
  ring

def normal (N : ℕ) : FiniteLaw (Idx N) where
  weight := weight N
  nonneg _ := sq_nonneg _
  total := by simpa using (spectral_sum N 0).symm

theorem moment (N k : ℕ) : (normal N).expect (fun i => node N i ^ k) =
    (jacobi N ^ k) 0 0 := (spectral_sum N k).symm

theorem zero_mean (N : ℕ) : (normal N).expect (node N) = 0 := by
  simpa using (moment N 1).trans (by rw [pow_one,first])

theorem normal_rec (k : ℕ) (hk : k+1 ≤ N) :
    (normal N).expect (fun i => node N i ^ (k+2)) =
      ((k:ℝ)+1) * (normal N).expect (fun i => node N i ^ k) := by
  rw [moment,moment,recurrence k hk]

theorem standard (N : ℕ) : NormalMoments (normal N) (node N) N :=
  ⟨zero_mean N,normal_rec⟩

end Quadrature
end Visibility
