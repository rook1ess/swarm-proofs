module
public import Visibility.StarTally

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Real Listing
variable {n : ℕ} {b C : ℝ} {p : Edge n → ℝ} {f : ℕ → ℝ}

structure Sparse (p : Edge n → ℝ) (b : ℝ) : Prop where
  pos : 0 < (n:ℝ)
  nonneg : 0 ≤ b
  large : b ≤ n
  range : ∀ e, p e ∈ Set.Icc (0:ℝ) (b/n)

def intensity (p : Edge n → ℝ) (i : Fin n) := ∑ e ∈ star i, p e

theorem Sparse.coin_ok (h : Sparse p b) (e : Edge n) : p e ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(h.range e).1,(h.range e).2.trans ((div_le_one h.pos).mpr h.large)⟩

theorem Sparse.total (h : Sparse p b) : ∑ e, p e ≤ n*b := by
  apply (Finset.sum_le_sum (fun e _ => (h.range e).2)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have := h.pos
  exact (mul_le_mul_of_nonneg_right (edge_count n)
    (div_nonneg h.nonneg h.pos.le)).trans_eq (by field_simp)

theorem Sparse.intensity_range (h : Sparse p b) (i : Fin n) :
    intensity p i ∈ Set.Icc (0:ℝ) b := by
  refine ⟨Finset.sum_nonneg fun e _ => (h.range e).1,?_⟩
  apply (Finset.sum_le_sum fun e _ => (h.range e).2).trans
  rw [Finset.sum_const,nsmul_eq_mul,star_size]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (div_nonneg h.nonneg h.pos.le)).trans_eq (mul_div_cancel₀ _ h.pos.ne')

theorem Sparse.star_square (h : Sparse p b) (i : Fin n) :
    ∑ e ∈ star i, (p e)^2 ≤ b^2/n := by
  have he := Finset.sum_le_sum (s := star i) fun e _ =>
    mul_le_mul_of_nonneg_left (h.range e).2 (h.range e).1
  simp only [← sq,← Finset.sum_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (h.intensity_range i).2
    (div_nonneg h.nonneg h.pos.le)).trans_eq (by ring))

theorem Sparse.exp_degree (h : Sparse p b) (i : Fin n) :
    (coins p).expect (fun g => (4:ℝ)^degrees g i) ≤ exp (3*b) := by
  simp only [degree_tally]
  exact (tally_power h.coin_ok (by norm_num : (1:ℝ) ≤ 4) (star i)).trans
    (exp_le_exp.mpr (by have he := (h.intensity_range i).2;unfold intensity at he;linarith))

theorem Sparse.poisson (h : Sparse p b) (hf : Growth f C) (i : Fin n) :
    |(coins p).expect (fun g => f (degrees g i))-poissonAverage f (intensity p i)| ≤
      9*C*exp b*b^2/n := by
  simp only [degree_tally]
  apply (bernoulli_sum h.coin_ok hf (star i)).trans
  have := hf.nonneg
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.intensity_range i).2)
    (by positivity)) (h.star_square i) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end DegreeTest
end Visibility
