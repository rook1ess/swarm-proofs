module
public import Visibility.DegreeProfile

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real
variable {n : ℕ} {C b : ℝ} {L : Type*} [Fintype L] {M : SBM L} {f : ℕ → ℝ}

def err (M : SBM L) (d : Profile n) (k : ℕ) := histogramValue d k - n*frequencies M k
def discrepancy (M : SBM L) (d : Profile n) := ∑' k, |err M d k| * quad k

theorem err_series (M : SBM L) (d : Profile n) (h : Growth f C) :
    HasSum (fun k => err M d k*f k) ((∑ i, f (d i))-n*target M f) := by
  simpa only [err,sub_mul,mul_assoc] using
    (histogram_series d f).sub ((frequency_series M h).mul_left (n:ℝ))

theorem discrepancy_sum (M : SBM L) (d : Profile n) :
    HasSum (fun k => |err M d k| * quad k) (discrepancy M d) := by
  apply Summable.hasSum
  have h := (err_series M d quad_growth).summable.norm
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (quad_pos _)] using h

theorem discrepancy_nonneg (M : SBM L) (d : Profile n) : 0 ≤ discrepancy M d :=
  tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (quad_pos _).le

theorem discrepancy_le (M : SBM L) (d : Profile n) (hc : 0 ≤ C) (hf : ∀ k, |f k| ≤ C*quad k) :
    |(∑ i, f (d i))-n*target M f| ≤ C*discrepancy M d := by
  have hg : Growth f (C*3) := fun k => (hf k).trans
    ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (quad_growth k)) hc).trans_eq (by ring))
  have H := err_series M d hg
  have D := (discrepancy_sum M d).mul_left C
  rw [← D.tsum_eq,← H.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm H.summable.norm).trans
    (H.summable.norm.tsum_le_tsum ?_ D.summable)
  intro k
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)).trans_eq (by ring)

theorem scale_mul (b : ℝ) (hC : 0 ≤ C) : errorScale b C = C*errorScale b 1 := by
  have h : varianceCap b C = C^2*varianceCap b 1 := by unfold varianceCap;ring
  rw [errorScale,errorScale,h,sqrt_mul (sq_nonneg _),sqrt_sq hC]
  ring

theorem Window.spike_error (h : Window M b n) (k : ℕ) :
    (M.law n 1).expect (fun g => |err M (degrees g) k|) ≤
      (1/2:ℝ)^k*(errorScale b 1*sqrt n) := by
  have H := h.degree_rate (spike_growth k)
  rw [target_spike,scale_mul _ (by positivity),mul_assoc] at H
  exact H

end DegreeTest
end Visibility
