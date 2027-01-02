module

public import Astra.Efron

@[expose] public section
noncomputable section
namespace Astra.FiniteLaw
variable {I Y : Type*} [Fintype I] [Fintype Y]

theorem row_form_le (a : I → I → ℝ) (hs : ∀ i j, a i j = a j i)
    {B : ℝ} (hb : ∀ i, ∑ j, |a i j| ≤ B) (b : I → ℝ) :
    ∑ i, ∑ j, b i*b j*a i j ≤ B * ∑ i, b i^2 := by
  have h (i j : I) : 2*(b i*b j*a i j) ≤ b i^2*|a i j| + b j^2*|a j i| := by
    rw [hs j i]
    apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
    rw [abs_mul,abs_mul]
    nlinarith only [mul_nonneg (sq_nonneg (|b i|-|b j|)) (abs_nonneg (a i j)),
      congrArg (· * |a i j|) (sq_abs (b i)),congrArg (· * |a i j|) (sq_abs (b j))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have he : ∑ i, ∑ j, b j^2*|a j i| = ∑ i, b i^2 * ∑ j, |a i j| := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [he] at hsum
  have hh : ∑ i, b i^2 * ∑ j, |a i j| ≤ B * ∑ i, b i^2 := by
    rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)
  linarith

theorem gram_bound (p : FiniteLaw Y) (r : I → Y → ℝ)
    {B : ℝ} (hb : ∀ i, ∑ j, |p.expect (fun y => r i y*r j y)| ≤ B)
    (f : Y → ℝ) (hB : 0 ≤ B) :
    ∑ i, p.expect (fun y => f y*r i y)^2 ≤ B * p.expect (fun y => f y^2) := by
  let b i := p.expect fun y => f y*r i y
  let g y := ∑ i, b i*r i y
  have he : p.expect (fun y => f y*g y) = ∑ i, b i^2 := by
    unfold g
    simp only [Finset.mul_sum,expect_fintype_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_left_comm (f _) (b _),expect_mul_left]
    exact (sq (b i)).symm
  have hg : p.expect (fun y => g y^2) ≤ B * ∑ i, b i^2 := by
    have hs i j : p.expect (fun y => r i y*r j y) = p.expect (fun y => r j y*r i y) :=
      p.expect_congr fun _ => mul_comm _ _
    apply le_trans _ (row_form_le _ hs hb b)
    unfold g
    simp only [sq,Finset.sum_mul,Finset.mul_sum,expect_fintype_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [← expect_mul_left]
    exact p.expect_congr fun _ => by ring
  have hc := (p.expect_mul_sq_le f g).trans (mul_le_mul_of_nonneg_left hg
    (p.expect_nonneg fun _ => sq_nonneg _))
  rw [he,sq,← mul_assoc,mul_comm _ B] at hc
  change ∑ i, b i^2 ≤ _
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (b i))).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg hB (p.expect_nonneg fun _ => sq_nonneg _)
  exact le_of_mul_le_mul_right hc h

end Astra.FiniteLaw
