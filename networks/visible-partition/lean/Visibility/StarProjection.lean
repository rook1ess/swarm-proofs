module
public import Visibility.StarVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Dissipation
open NoiseFloor Function Real Astra.Binary
variable {n : ℕ} {p : Edge n → FiniteLaw Bool} {R : Fin n → Graph n → ℝ} {C : ℝ}

theorem covariance_square {X : Type*} [Fintype X] (P : FiniteLaw X) (F G : X → ℝ) :
    P.covariance F G ^ 2 ≤ P.covariance F F * P.covariance G G := by
  rw [covariance_centered,covariance_centered P F F,covariance_centered P G G]
  simp only [← sq]
  exact P.expect_mul_sq_le _ _

theorem project_sum (p : Edge n → FiniteLaw Bool) (w : Fin n → ℝ) (F : Graph n → ℝ) :
    (pi p).covariance (total fun i g => w i * R i g) F =
      ∑ i, w i * (pi p).covariance (R i) F := by
  unfold total
  simp only [covariance,Finset.sum_mul,expect_fintype_sum,mul_sub,
    Finset.sum_sub_distrib,mul_assoc,expect_mul_left]

theorem star_cost (h : Stars p R C) (i : Fin n) (u : ℝ) :
    (pi p).covariance (fun g => u * R i g) (fun g => u * R i g) ≤ u^2*C := by
  apply (covariance_le _ _ 0).trans
  simp only [sub_zero,mul_pow,expect_mul_left]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
    (expect_nonneg (pi p) (fun g => (one_div_pos.mpr (h.pos i g)).le))).trans (h.second i))
    (sq_nonneg _)

/-- The sum of squared projections on centered single-star likelihood
ratios is bounded by one global conditional variance. -/
theorem star_projection (hc : 0 ≤ C) (h : Stars p R C) (F : Graph n → ℝ) :
    ∑ i, ((pi p).covariance (R i) F)^2 ≤ 2*C*(pi p).covariance F F := by
  let w := fun i => (pi p).covariance (R i) F
  let S := fun i g => w i*R i g
  have hs (i) : LocalStar i (S i) := by
    intro g e v h₁ h₂
    simp only [S,h.star i g e v h₁ h₂]
  have hu : (pi p).covariance (total S) F = ∑ i, w i ^ 2 := by
    rw [show S = fun i g => w i*R i g from rfl,project_sum]
    simp only [w,sq]
  have hv : (pi p).covariance (total S) (total S) ≤ 2*((∑ i, w i^2)*C) := by
    apply (star_variance p hs).trans
    rw [Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => star_cost h i (w i)) two_pos.le
  have hp := covariance_self_nonneg (pi p) F
  have hh := (covariance_square (pi p) (total S) F).trans (mul_le_mul_of_nonneg_right hv hp)
  rw [hu] at hh
  change ∑ i, w i^2 ≤ _
  rcases (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (w i)).eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [hh]

end Dissipation
end Visibility
