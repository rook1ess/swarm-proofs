module
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Star
public import Astra.FiniteLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Matrix Real
abbrev Idx (N : ℕ) := Fin (N+1)

def lower (N : ℕ) : Matrix (Idx N) (Idx N) ℝ :=
  Matrix.of fun i j => if i.val+1 = j.val then sqrt (j.val:ℝ) else 0

def jacobi (N : ℕ) := lower N + (lower N)ᵀ

variable {N : ℕ}

theorem lower_apply (i j : Idx N) :
    lower N i j = if i.val+1 = j.val then sqrt (j.val:ℝ) else 0 := rfl

theorem symmetric (N : ℕ) : (jacobi N).IsHermitian := by
  ext i j
  simp [jacobi,add_comm]

theorem above (i j : Idx N) (hi : i.val < N) :
    (lower N * (lower N)ᵀ) i j = if i=j then (i.val:ℝ)+1 else 0 := by
  let a : Idx N := ⟨i.val+1,Nat.succ_lt_succ hi⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single a]
  · rw [transpose_apply,lower_apply,lower_apply]
    dsimp only [a]
    by_cases h : i=j
    · subst j
      simp [← sq,Real.sq_sqrt (show 0 ≤ (i.val:ℝ)+1 by positivity)]
    have hh : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
    simp [hh,h]
  · intro k _ hk
    have he : i.val+1 ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [lower_apply,he]
  · simp

theorem below (i j : Idx N) :
    ((lower N)ᵀ * lower N) i j = if i=j then (i.val:ℝ) else 0 := by
  rw [Matrix.mul_apply]
  by_cases he : i.val = 0
  · simp [lower_apply,he]
  let a : Idx N := ⟨i.val-1,by omega⟩
  have ha : a.val+1 = i.val := by dsimp only [a]; omega
  rw [Finset.sum_eq_single a]
  · rw [transpose_apply,lower_apply,lower_apply,ha]
    by_cases h : i=j
    · subst j
      simp [← sq,Real.sq_sqrt]
    have hh : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [hh,h]
  · intro k _ hk
    have hh : k.val+1 ≠ i.val := by
      intro h; apply hk; apply Fin.ext; omega
    simp [lower_apply,hh]
  · simp

theorem commute (i j : Idx N) (hi : i.val < N) :
    (lower N * jacobi N) i j =
    (jacobi N * lower N) i j + (1 : Matrix (Idx N) (Idx N) ℝ) i j := by
  rw [jacobi,mul_add,add_mul,Matrix.add_apply,Matrix.add_apply,above i j hi,below,
    Matrix.one_apply]
  split <;> ring

theorem lower_zero (i : Idx N) : lower N i 0 = 0 := by simp [lower_apply]

theorem row_zero (j : Idx N) : jacobi N 0 j = lower N 0 j := by
  simp [jacobi,lower_zero]

theorem outside (i j : Idx N) (h : i.val+1 < j.val) : jacobi N i j = 0 := by
  simp [jacobi,lower_apply,h.ne,show j.val+1 ≠ i.val by omega]

end Quadrature
end Visibility
