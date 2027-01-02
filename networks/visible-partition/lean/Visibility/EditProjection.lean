module
public import Visibility.EditGram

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

variable {A : Side (Labels n L) Y} {R : Side (Labels n L) Z}

omit [Fintype L] in
theorem GramBound.append {K : ℝ} (h : GramBound A C) (g : Edits R D)
    (hD : 0 ≤ D)
    (hk : ∀ x a i, cross A x (edits x a i) (edits x a i) ≤ K) :
    GramBound (A.append R) (C+K*D) := by
  intro x a u
  rw [joint_edits _ g,add_mul]
  apply add_le_add (h x a u)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc, mul_comm (K*D)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ zero_le_one).trans ((g x a).1 i)) (cross_nonneg A _ _))
  exact mul_le_mul_of_nonneg_right (hk x a i) hD

omit [Fintype L] in
theorem GramBound.project (h : GramBound A C) (hp : 0 ≤ C) (x : Labels n L) (a : L) (F : Y → ℝ) :
    ∑ i, ((A.kernel (edits x a i)).expect F-(A.kernel x).expect F)^2 ≤
    C*var (A.kernel x) F := by
  let u := fun i => (A.kernel (edits x a i)).expect F-(A.kernel x).expect F
  have he := (Dissipation.covariance_square (A.kernel x) (weighted A x (edits x a) u) F).trans
    (mul_le_mul_of_nonneg_right (h x a u) (variance_nonneg _ _))
  rw [weighted_cov] at he
  change (∑ i, u i * u i)^2 ≤ C * (∑ i, u i^2) * var (A.kernel x) F at he
  simp only [← sq] at he
  change (∑ i, u i ^ 2) ≤ _
  rcases (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (u i)).eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg hp (variance_nonneg _ _)
  apply le_of_mul_le_mul_left _ hz
  linarith only [he]

end MarkFlow
end Visibility
