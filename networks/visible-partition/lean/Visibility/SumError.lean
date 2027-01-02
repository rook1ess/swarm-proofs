module
public import Visibility.MeanSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Real
variable {n : ℕ} {A : Type*} [Fintype A]

theorem mean_error (p : FiniteLaw A) (f : A → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ a, |f a| ≤ B) (n : ℕ) :
    (FiniteLaw.pi fun _ : Fin n => p).expect
      (fun x => |∑ i, f (x i) - n*p.expect f|) ≤ 2*B*sqrt n := by
  let P := fun _ : Fin n => p
  let F := fun _ : Fin n => f
  have hv := total_variance P F (fun _ => hf)
  have he : (FiniteLaw.pi P).expect (totalValue F) = n*p.expect f := by
    rw [total_mean]
    simp only [P,F,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [covariance_centered,he] at hv
  rw [← sq_le_sq₀ (expect_nonneg _ fun _ => abs_nonneg _) (by positivity)]
  apply (sq_expect_le_expect_sq _ _).trans
  simp only [sq_abs,mul_pow,sq_sqrt (Nat.cast_nonneg n)]
  simp only [← sq] at hv
  exact hv.trans_eq (by ring)

theorem fluctuations (p : FiniteLaw A) (f : A → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : p.covariance f f ≤ n*C) :
    p.expect (fun x => |f x - p.expect f|) ≤ sqrt C*sqrt n := by
  rw [← sq_le_sq₀ (expect_nonneg _ fun _ => abs_nonneg _) (by positivity)]
  apply (sq_expect_le_expect_sq _ _).trans
  rw [covariance_centered] at h
  simp only [sq_abs,mul_pow,sq_sqrt (Nat.cast_nonneg n),sq_sqrt hc]
  simp only [← sq] at h
  exact h.trans_eq (mul_comm _ _)

end Listing
end Visibility
