module
public import Visibility.PinRemove

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X I A : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)

def defect (P : FiniteLaw X) :=
  p.expect fun i => p.expect fun j =>
    ∑ b, ∑ a, |P.covariance (indic (V i) a) (indic (V j) b)|

omit [DecidableEq A] in
theorem abs_sum_bound (g : A → ℝ) : (∑ a, |g a|)^2 ≤
    (Fintype.card A:ℝ) * ∑ a, (g a)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : A => (1:ℝ)) (fun i => |g i|)

omit [DecidableEq A] in
theorem two_sum_bound (g : A → A → ℝ) :
    (∑ b, ∑ a, |g a b|)^2 ≤ (Fintype.card A:ℝ)^2 * ∑ b, ∑ a, (g a b)^2 := by
  have H := abs_sum_bound (fun b => ∑ a, |g a b|)
  have hh (b) : 0 ≤ ∑ a, |g a b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [abs_of_nonneg (hh _)] at H
  apply H.trans
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => abs_sum_bound (fun a => g a b)

theorem defect_sq : defect p V P ^ 2 ≤ (Fintype.card A:ℝ)^2 * dependence p V P := by
  rw [dependence,← expect_mul_left]
  apply (sq_expect_le_expect_sq _ _).trans
  apply expect_mono
  intro i
  rw [← expect_mul_left]
  exact (sq_expect_le_expect_sq _ _).trans (expect_mono _ fun j =>
    two_sum_bound (fun a b => P.covariance (indic (V i) a) (indic (V j) b)))

theorem defect_small (m : ℕ) : randomPins p V m (defect p V) P ≤
    (Fintype.card A:ℝ) / Real.sqrt m := by
  have he := pins_mono p V P m (show (fun Q => defect p V Q ^ 2) ≤
    (fun Q => (Fintype.card A:ℝ)^2 * dependence p V Q) from defect_sq p V)
  rw [pins_mul] at he
  have h := (pins_jensen p V P m (defect p V)).trans (he.trans
    (mul_le_mul_of_nonneg_left (pinning_bound p V P m) (sq_nonneg _)))
  apply (le_abs_self _).trans
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [mul_one_div] using h

theorem covariance_expand (v u : X → A) (g h : A → ℝ) :
    P.covariance (fun x => g (v x)) (fun x => h (u x)) =
      ∑ b, ∑ a, g a * h b * P.covariance (indic v a) (indic u b) := by
  have he (x) : g (v x) = ∑ a, g a * indic v a x := by simp [indic]
  have hh (x) : h (u x) = ∑ a, h a * indic u a x := by simp [indic]
  have hp (x) : g (v x) * h (u x) =
      ∑ b, ∑ a, g a * h b * (indic v a x * indic u b x) := by
    rw [he,hh,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [covariance]
  simp only [hp,expect_fintype_sum,expect_mul_left]
  have h₁ : P.expect (fun x => g (v x)) = ∑ a, g a * P.expect (indic v a) := by
    simp only [he,expect_fintype_sum,expect_mul_left]
  have h₂ : P.expect (fun x => h (u x)) = ∑ b, h b * P.expect (indic u b) := by
    simp only [hh,expect_fintype_sum,expect_mul_left]
  rw [h₁,h₂,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [covariance]; ring

theorem cov_control (v u : X → A) (g h : A → ℝ) {B : ℝ}
    (hg : ∀ a, |g a| ≤ B) (hh : ∀ a, |h a| ≤ B) :
    P.covariance (fun x => g (v x)) (fun x => h (u x)) ≤
      B^2 * ∑ b, ∑ a, |P.covariance (indic v a) (indic u b)| := by
  rw [covariance_expand,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hg a) (hh b) (abs_nonneg _)
    ((abs_nonneg _).trans (hg a))) (abs_nonneg _)

theorem variance_table (g : I → A → ℝ) {B : ℝ} (hg : ∀ i a, |g i a| ≤ B) :
    let S := fun x => p.expect fun i => g i (V i x)
    P.covariance S S ≤ B^2 * defect p V P := by
  let G := fun (i : I) x => g i (V i x)
  have hp (r : I → ℝ) : (p.expect r) * (p.expect r) =
      p.expect (fun i => p.expect (fun j => r i * r j)) := by
    simp only [expect_mul_left,expect_mul_right]
  have he : P.covariance (fun x => p.expect fun i => G i x) (fun x => p.expect fun i => G i x) =
      p.expect (fun i => p.expect fun j => P.covariance (G i) (G j)) := by
    rw [covariance,swap_expect P p (fun x i => G i x),hp]
    have h (x) := hp (fun i => G i x)
    simp only [h]
    rw [swap_expect,← expect_sub]
    refine expect_congr _ fun i => ?_
    rw [swap_expect,← expect_sub]
    rfl
  dsimp only
  apply he.le.trans
  rw [defect,← expect_mul_left]
  apply expect_mono
  intro i
  rw [← expect_mul_left]
  exact expect_mono _ fun j => cov_control P _ _ _ _ (hg i) (hg j)

end Pin
end Visibility
