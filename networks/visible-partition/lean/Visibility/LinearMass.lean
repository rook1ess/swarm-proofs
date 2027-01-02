module
public import Visibility.DegreePosterior
public import Visibility.MeanSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] (M : Mother A) {n : ℕ}

def weights (y : Labels n A) := M.w ∘ y
def squareCost (y : Labels n A) := cost n (∑ i, M.w (y i)) (n*M.mean)
def prefactor (m : ℕ) (d : Profile n) :=
  exp (n*M.mean^2/2) * (∏ i, M.partition (d i)) / (n:ℝ)^m

theorem prefactor_pos (hn : 0 < (n:ℝ)) (m : ℕ) (d : Profile n) : 0 < M.prefactor m d :=
  div_pos (mul_pos (exp_pos _) (Finset.prod_pos (fun _ _ => M.partition_pos _))) (by positivity)

theorem square_eq (hn : 0 < (n:ℝ)) (y : Labels n A) :
    -massRate (M.weights y) =
      n*M.mean^2/2 - M.squareCost y + ∑ i, -M.rate (y i) := by
  simp only [weights,Function.comp_apply,massRate,squareCost,cost,rate,
    Finset.sum_neg_distrib,← Finset.sum_mul]
  field_simp
  ring

theorem posterior_mass (hn : 0 < (n:ℝ)) (m : ℕ) (d : Profile n) (y : Labels n A) :
    (M.labels n).weight y * baseTerm (M.weights y) m d =
      M.prefactor m d * (M.cond d).weight y * exp (-M.squareCost y) := by
  rw [baseTerm,M.square_eq hn y,sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_sum]
  simp only [prefactor,cond,posterior,score,FiniteLaw.pi,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    labels,weights,Function.comp_apply]
  have hp : 0 < ∏ i, M.partition (d i) := Finset.prod_pos fun _ _ => M.partition_pos _
  field_simp

theorem base_factor (hn : 0 < (n:ℝ)) (m : ℕ) (d : Profile n) :
    baseMass (M.labels n) M.weights m d =
      M.prefactor m d * (M.cond d).expect (fun y => exp (-M.squareCost y)) := by
  simp only [baseMass,expect,Finset.mul_sum,posterior_mass M hn,mul_assoc]

theorem base_dominates (hn : 0 < (n:ℝ)) (m : ℕ) (d : Profile n)
    (f : Labels n A → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (M.labels n).expect (fun y => baseTerm (M.weights y) m d * f y) ≤
      M.prefactor m d * (M.cond d).expect f := by
  rw [expect,expect,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_assoc,posterior_mass M hn,← mul_assoc]
  have hc : 0 ≤ M.squareCost y := div_nonneg (sq_nonneg _) (by positivity)
  rw [mul_assoc (M.prefactor m d) ((M.cond d).weight y)]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  rw [← mul_assoc]
  exact mul_le_of_le_one_right
    (mul_nonneg (M.prefactor_pos hn _ _).le ((M.cond d).nonneg _))
    (Real.exp_le_one_iff.mpr (by linarith))

end Mother
end Visibility
