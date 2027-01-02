module
public import Visibility.OrthogonalMarks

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

def weighted (W : Side X Y) (x : X) (a : I → X) (u : I → ℝ) (y : Y) :=
  ∑ i, u i * shift W x (a i) y

omit [Fintype X] in
theorem weighted_cov (x : X) (a : I → X) (u : I → ℝ) (f : Y → ℝ) :
    (W.kernel x).covariance (weighted W x a u) f =
      ∑ i, u i*((W.kernel (a i)).expect f-(W.kernel x).expect f) := by
  unfold weighted
  simp only [shift_difference W x,covariance,Finset.sum_mul,expect_fintype_sum,
    Finset.sum_sub_distrib,mul_sub,mul_assoc,expect_mul_left]

omit [Fintype X] in
theorem weighted_var (x : X) (a : I → X) (u : I → ℝ) :
    var (W.kernel x) (weighted W x a u) =
    ∑ i, ∑ j, u i*u j*(cross W x (a i) (a j)-1) := by
  rw [var,weighted_cov]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift_difference W x]
  unfold weighted
  simp only [← shift_cov,covariance,Finset.mul_sum,expect_fintype_sum,
    Finset.sum_sub_distrib,mul_sub,mul_assoc,expect_mul_left,mul_left_comm (shift W x (a i) _),
    mul_left_comm ((W.kernel x).expect (shift W x (a i)))]

variable (A : Side (Labels n L) Y) {R : Side (Labels n L) Z}

def edits (x : Labels n L) (a : L) (i : Fin n) := update x i a

def GramBound (C : ℝ) : Prop :=
  ∀ (x : Labels n L) (a : L) (u : Fin n → ℝ),
    var (A.kernel x) (weighted A x (edits x a) u) ≤ C * ∑ i, u i^2

omit [Fintype L] in
theorem joint_edits (h : Edits R D) (x : Labels n L) (a : L) (u : Fin n → ℝ) :
    var ((A.append R).kernel x) (weighted (A.append R) x (edits x a) u) =
    var (A.kernel x) (weighted A x (edits x a) u) +
      ∑ i, u i^2*cross A x (edits x a i) (edits x a i)*
        (cross R x (edits x a i) (edits x a i)-1) := by
  rw [weighted_var,weighted_var,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [append_cross];ring
  · intro j _ hj
    rw [append_cross,edits,edits,(h x a).2 i j hj.symm,mul_one,sub_self]
  · simp

end MarkFlow
end Visibility
