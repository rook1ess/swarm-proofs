module
public import Visibility.DegreeBias

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real
variable {n : ℕ} {b C : ℝ} {L : Type*} [Fintype L] {M : SBM L} {f : ℕ → ℝ}

def errorScale (b C : ℝ) :=
  sqrt (varianceCap b C) + 9*C*exp b*b^2 + 9*C*exp b*b + 2*(C*exp b)

theorem error_nonneg (hb : 0 ≤ b) (hc : 0 ≤ C) : 0 ≤ errorScale b C := by
  unfold errorScale
  positivity

theorem Window.conditional_error (h : Window M b n) (hf : Growth f C) (x : Labels n L) :
    (M.channel 1 x).expect (fun g => |statistic f g - n*target M f|) ≤
      sqrt (varianceCap b C)*sqrt n + 9*C*exp b*b^2 + |channelValue M f x - n*target M f| := by
  let P := M.channel 1 x
  apply (P.expect_mono fun g =>
    abs_sub_le (statistic f g) (P.expect (statistic f)) (n*target M f)).trans
  rw [expect_add,expect_const,add_assoc]
  exact add_le_add ((h.sparse x).deviation hf)
    ((abs_sub_le _ (channelValue M f x) _).trans (add_le_add ((h.sparse x).bias hf) le_rfl))

theorem sqrt_ge (hn : 0 < (n:ℝ)) : 1 ≤ sqrt n := by
  have h : 1 ≤ n := Nat.cast_pos.mp hn
  have hh : (1:ℝ) ≤ n := by exact_mod_cast h
  exact (sqrt_one.symm.trans_le (sqrt_le_sqrt hh))

theorem Window.degree_rate (h : Window M b n) (hf : Growth f C) :
    (M.law n 1).expect (fun g => |statistic f g - n*target M f|) ≤
      errorScale b C * sqrt n := by
  rw [Model.law,output_expect]
  apply (expect_mono _ (h.conditional_error hf)).trans
  rw [expect_add,expect_const]
  apply (add_le_add le_rfl (h.target_error hf)).trans
  have hb := h.nonneg
  have hc := hf.nonneg
  have ht := sqrt_ge h.pos
  unfold errorScale
  linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ 9*C*exp b*b^2) ht,
    le_mul_of_one_le_right (by positivity : 0 ≤ 3*C*exp b*b) ht]

theorem Window.degree_probability (h : Window M b n) (hf : Growth f C) {K : ℝ} (hk : 0 < K) :
    prob (M.law n 1) (fun g => K*sqrt n < |statistic f g - n*target M f|) ≤
      errorScale b C / K := by
  have hn := h.pos
  rw [← mul_le_mul_iff_left₀ (show 0 < K*sqrt n by positivity),prob,← expect_mul_right]
  apply le_trans _ ((h.degree_rate hf).trans_eq (by field_simp))
  apply expect_mono
  intro g
  unfold hit
  split
  · rename_i hh
    simpa using hh.le
  rw [zero_mul]
  exact abs_nonneg _

end DegreeTest
end Visibility
