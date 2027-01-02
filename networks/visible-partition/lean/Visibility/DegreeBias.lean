module
public import Visibility.DegreeChannel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real
variable {n : ℕ} {b C : ℝ} {L : Type*} [Fintype L] {M : SBM L} {f : ℕ → ℝ}

def rowMean (M : SBM L) (f : ℕ → ℝ) (a : L) := poissonAverage f (M.degree a)
def target (M : SBM L) (f : ℕ → ℝ) := M.prior.expect (rowMean M f)
def channelValue (M : SBM L) (f : ℕ → ℝ) (x : Labels n L) :=
  ∑ i, poissonAverage f (intensity (M.rate 1 x) i)

theorem Window.row_bound (h : Window M b n) (hf : Growth f C) (a : L) :
    |rowMean M f a| ≤ C*exp b :=
  (hf.bound (h.degree_range a).1).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (h.degree_range a).2) hf.nonneg)

theorem Window.row_error (h : Window M b n) (hf : Growth f C) (i : Fin n) :
    (M.iid n).expect (fun x =>
      |poissonAverage f (intensity (M.rate 1 x) i) - rowMean M f (x i)|) ≤
      3*C*exp b * ((2*b*sqrt n+b)/n) := by
  apply (expect_mono _ (fun x =>
    hf.lip (h.degree_range (x i)) ((h.sparse x).intensity_range i))).trans
  rw [expect_mul_left]
  have := hf.nonneg
  exact mul_le_mul_of_nonneg_left (h.intensity_error i) (by positivity)

theorem Window.total_error (h : Window M b n) (hf : Growth f C) :
    (M.iid n).expect (fun x => |channelValue M f x - ∑ i, rowMean M f (x i)|) ≤
      3*C*exp b * (2*b*sqrt n+b) := by
  simp only [channelValue,← Finset.sum_sub_distrib]
  apply (expect_mono _ (fun x => Finset.abs_sum_le_sum_abs
    (fun i => poissonAverage f (intensity (M.rate 1 x) i) - rowMean M f (x i)) Finset.univ)).trans
  rw [expect_fintype_sum (M.iid n) (fun i x =>
    |poissonAverage f (intensity (M.rate 1 x) i)-rowMean M f (x i)|)]
  apply (Finset.sum_le_sum (fun i _ => h.row_error hf i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,
    mul_div_cancel₀ _ h.pos.ne']

theorem Window.target_error (h : Window M b n) (hf : Growth f C) :
    (M.iid n).expect (fun x => |channelValue M f x - n*target M f|) ≤
      3*C*exp b * (2*b*sqrt n+b) + 2*(C*exp b)*sqrt n := by
  have H := hf.nonneg
  apply (expect_mono _ fun x => abs_sub_le (channelValue M f x)
    (∑ i, rowMean M f (x i)) (n*target M f)).trans
  rw [expect_add]
  exact add_le_add (h.total_error hf)
    (mean_error M.prior (rowMean M f) (by positivity) (h.row_bound hf) n)

end DegreeTest
end Visibility
