module
public import Visibility.DegreeVariation
public import Visibility.StarParameter
public import Visibility.SumError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real
variable {n : ℕ} {C b : ℝ} {p : Edge n → ℝ} {f : ℕ → ℝ}

def varianceCap (b C : ℝ) := b*(2*(64*C^2*exp (3*b)))

theorem Sparse.swing (h : Sparse p b) (hf : Growth f C) (e : Edge n) :
    (coins p).expect (DegreeTest.swing (statistic f) e) ≤ 64*C^2*exp (3*b) := by
  apply ((coins p).expect_mono fun g => hf.swing_bound g e).trans
  rw [expect_mul_left,expect_add]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (h.exp_degree e.val.1) (h.exp_degree e.val.2)) (by positivity)).trans_eq (by ring)

theorem Sparse.variance (h : Sparse p b) (hf : Growth f C) :
    (coins p).covariance (statistic f) (statistic f) ≤ n*varianceCap b C := by
  apply (coin_variance h.coin_ok (statistic f) (h.swing hf)).trans
  exact (mul_le_mul_of_nonneg_right h.total (by positivity)).trans_eq (mul_assoc _ _ _)

theorem Sparse.deviation (h : Sparse p b) (hf : Growth f C) :
    (coins p).expect (fun g => |statistic f g - (coins p).expect (statistic f)|) ≤
      sqrt (varianceCap b C)*sqrt n := by
  have := h.nonneg
  exact fluctuations _ _ (by unfold varianceCap;positivity) (h.variance hf)

theorem Sparse.bias (h : Sparse p b) (hf : Growth f C) :
    |(coins p).expect (statistic f) - ∑ i, poissonAverage f (intensity p i)| ≤
      9*C*exp b*b^2 := by
  unfold statistic
  rw [expect_fintype_sum (coins p) (fun i g => f (degrees g i)),← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => h.poisson hf i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ h.pos.ne']

end DegreeTest
end Visibility
