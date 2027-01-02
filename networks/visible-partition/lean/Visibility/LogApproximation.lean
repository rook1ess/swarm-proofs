module
public import Visibility.PowerApproximation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MonoRay
open MeasureTheory Real
variable {I : Type*} [Fintype I] {a x : I → ℝ} {s ε : ℝ} {S : Finset ℕ} {p : ℕ → ℝ}


def term (k : ℕ) (y : ℝ) := -((-1:ℝ)^(k+1)/(k+1))*y^(k+1)

theorem log_terms {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    HasSum (fun k => term k y) (log (1+y)) := by
  have hs : |-y| < 1 := by rw [abs_neg,abs_of_nonneg hy.1];linarith only [hy.2]
  have he := (Real.hasSum_pow_div_log_of_abs_lt_one hs).neg
  rw [neg_neg,sub_neg_eq_add] at he
  apply he.congr_fun
  intro k
  rw [term,neg_pow]
  ring

theorem profile_range (hs : 0 ≤ s) (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hu : ∑ i, a i ≤ 1/2) :
    profile a x s ∈ Set.Icc (0:ℝ) (1/2) :=
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (Real.rpow_nonneg (hx i).1 s),
    (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (ha i) (Real.rpow_le_one (hx i).1 (hx i).2 hs)).trans hu⟩

theorem Fits.term_bound (he : 0 ≤ ε) (h : Fits S p s ε) (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hu : ∑ i, a i ≤ 1/2) (k : ℕ) :
    |term k (profile a x s)-∑ n ∈ S, p n*term k (profile a x (n:ℝ))| ≤ ε*(1/2)^k := by
  let c := -((-1:ℝ)^(k+1)/(k+1))
  have hc : |c| ≤ 1 := by
    unfold c
    rw [abs_neg,abs_div,abs_pow,abs_neg,
      abs_one,one_pow,abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
    exact (div_le_one (by positivity)).mpr (by simp)
  change |c*_ -∑ n ∈ S, p n*(c*_)| ≤ _
  simp_rw [mul_left_comm (p _) c]
  rw [← Finset.mul_sum,← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hc).trans
  apply (h.powers ha hx (k+1)).trans
  apply mul_le_mul_of_nonneg_left _ he
  exact (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => ha i)) hu _).trans
    (by rw [pow_succ];exact mul_le_of_le_one_right (by positivity) (by norm_num))

theorem Fits.log_bound (he : 0 ≤ ε) (hs : 0 ≤ s) (h : Fits S p s ε) (ha : ∀ i, 0 ≤ a i)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hu : ∑ i, a i ≤ 1/2) :
    |log (1+profile a x s)-∑ n ∈ S, p n*log (1+profile a x (n:ℝ))| ≤ 2*ε := by
  have hl (z : ℝ) (hz : 0 ≤ z) := log_terms (profile_range hz ha hx hu)
  have hh := (hl s hs).sub (hasSum_sum (s := S) fun n _ =>
    (hl (n:ℝ) (by positivity)).mul_left (p n))
  have hg := (hasSum_geometric_of_lt_one
    (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)).mul_left ε
  rw [show ε*(1-(1:ℝ)/2)⁻¹ = 2*ε by ring] at hg
  rw [← Real.norm_eq_abs]
  apply hh.norm_le_of_bounded hg
  intro k
  rw [Real.norm_eq_abs]
  exact h.term_bound he ha hx hu k

end MonoRay
end Visibility
