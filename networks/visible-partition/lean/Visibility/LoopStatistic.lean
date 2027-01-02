module
public import Visibility.LoopLevel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open DegreeTest Cycles
variable {n K : ℕ} {L : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {w : ℕ → ℝ}

def measured (w : ℕ → ℝ) (K : ℕ) (g : Graph n) :=
  ∑ i ∈ Finset.range K, weight i*loops w (evenIndex i) g

def predicted (M : SBM L) (w : ℕ → ℝ) (K : ℕ) :=
  ∑ i ∈ Finset.range K, weight i * idealCount M w (evenIndex i)

theorem measured_error (h : Window M K n) (hw : UnitWeight w) :
    |(M.law n 1).expect (measured w K) - predicted M w K| ≤ meanBudget K n := by
  unfold measured predicted
  simp only [expect_sum,expect_mul_left,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_pos (weight_pos i)]
  exact mul_le_mul_of_nonneg_left (loop_bias h hw _) (weight_pos i).le

theorem covariance_expand (P : FiniteLaw (Graph n)) (w : ℕ → ℝ) (K : ℕ) :
    P.covariance (measured w K) (measured w K) =
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, weight i * weight j *
      P.covariance (loops w (evenIndex i)) (loops w (evenIndex j)) := by
  have he (g : Graph n) : measured w K g * measured w K g =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, weight i * weight j *
        (loops w (evenIndex i) g * loops w (evenIndex j) g) := by
    rw [measured,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [covariance]
  simp only [he,expect_sum,expect_mul_left]
  have h : P.expect (measured w K) =
      ∑ i ∈ Finset.range K, weight i * P.expect (loops w (evenIndex i)) := by
    unfold measured
    simp only [expect_sum,expect_mul_left]
  rw [h,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [covariance]; ring

theorem diagonal_sum {i : ℕ} (hi : i ∈ Finset.range K) (a : ℝ) :
    (∑ j ∈ Finset.range K, weight i*weight j*(a*Cycles.diag (evenIndex i) (evenIndex j))) =
      weight i*a := by
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ h => by
    have hn : evenIndex i ≠ evenIndex j := by unfold evenIndex;omega
    simp [Cycles.diag,hn])]
  rw [Cycles.diag,ite_eq_left rfl,weight]
  field_simp

theorem measured_variance (h : Window M K n) (hw : UnitWeight w) :
    (M.law n 1).covariance (measured w K) (measured w K) ≤
      predicted M (fun i => w i^2) K + varianceBudget K n := by
  rw [covariance_expand,predicted,varianceBudget,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← diagonal_sum hi,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (loop_covariance h hw _ _)
    (mul_pos (weight_pos _) (weight_pos _)).le

theorem estimates (M : SBM L) (hw : UnitWeight w) :
    ∀ᶠ n in atTop,
      |(M.law n 1).expect (measured w (level n)) - predicted M w (level n)| ≤ 1 ∧
      (M.law n 1).covariance (measured w (level n)) (measured w (level n)) ≤
        predicted M (fun i => w i^2) (level n) + 1 := by
  filter_upwards [level_window M,level_ok] with n hn he
  exact ⟨(measured_error hn hw).trans he.2.1,
    (measured_variance hn hw).trans (add_le_add le_rfl he.2.2)⟩

end Weighted
end Visibility
