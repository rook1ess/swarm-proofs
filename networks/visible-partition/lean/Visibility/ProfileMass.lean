module
public import Visibility.EdgeCopies
public import Astra.Poisson

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature Real
variable {n : ℕ}

def massRate (w : Fin n → ℝ) := (∑ i, w i)^2/(2*n)
def baseTerm (w : Fin n → ℝ) (m : ℕ) (d : Fin n → ℕ) :=
  exp (-massRate w) * (∏ i, w i ^ d i) / (n:ℝ)^m

def countTerm (w : Fin n → ℝ) (m : ℕ) :=
  exp (-massRate w) * (massRate w ^ m / (m.factorial:ℝ))

theorem mass_nonneg (w : Fin n → ℝ) : 0 ≤ massRate w := by
  unfold massRate
  positivity

theorem all_sequences (w : Fin n → ℝ) (m : ℕ) :
    (∑ x : Ends n m, baseTerm w m (histogram x)) = multiplicity m * countTerm w m := by
  have hx : (∑ x : Ends n m, ∏ j, w (x j)) = (∑ i, w i)^(2*m) := by
    rw [Fintype.prod_sum (fun _ : Slots (Fin m) => w) |>.symm]
    simp [Slots,mul_comm]
  simp only [baseTerm,← histogram_prod,← Finset.sum_div,← Finset.mul_sum,hx,
    multiplicity,countTerm,massRate,div_pow,mul_pow,← pow_mul]
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  by_cases hn : n = 0
  · subst n
    cases m <;> simp
  field_simp

theorem count_total (w : Fin n → ℝ) (S : Finset ℕ) : ∑ m ∈ S, countTerm w m ≤ 1 := by
  have hu := (NormedSpace.expSeries_div_hasSum_exp (massRate w)).mul_left (exp (-massRate w))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
  have hh : HasSum (countTerm w) 1 := hu
  have hx := mass_nonneg w
  exact hh.summable.sum_le_tsum S (fun m _ => by unfold countTerm;positivity) |>.trans_eq hh.tsum_eq

end Listing
end Visibility
