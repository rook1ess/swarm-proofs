module
public import Visibility.ProfileError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Real
variable {n : ℕ} {b : ℝ} {L : Type*} [Fintype L] {M : SBM L}

def profileScale (b : ℝ) := (∑' k, quad k*(1/2:ℝ)^k)*errorScale b 1

theorem profile_nonneg (hb : 0 ≤ b) : 0 ≤ profileScale b :=
  mul_nonneg (tsum_nonneg fun _ => mul_nonneg (quad_pos _).le (by positivity))
    (error_nonneg hb zero_le_one)

theorem Window.profile_rate (h : Window M b n) :
    (M.law n 1).expect (fun g => discrepancy M (degrees g)) ≤ profileScale b*sqrt n := by
  have H := expect_series (M.law n 1) (f := fun k g => |err M (degrees g) k| * quad k)
    (g := fun g => discrepancy M (degrees g)) (fun g => discrepancy_sum M (degrees g))
  have D := (quad_series.hasSum.mul_right (errorScale b 1)).mul_right (sqrt n)
  rw [profileScale,← H.tsum_eq,← D.tsum_eq]
  refine H.summable.tsum_le_tsum ?_ D.summable
  intro k
  rw [expect_mul_right]
  exact (mul_le_mul_of_nonneg_right (h.spike_error k) (quad_pos _).le).trans_eq (by ring)

def threshold (b : ℝ) := 8*profileScale b+1

theorem threshold_pos (hb : 0 ≤ b) : 0 < threshold b :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (profile_nonneg hb)) one_pos

theorem Window.profile_rare (h : Window M b n) :
    prob (M.law n 1) (fun g => ¬ discrepancy M (degrees g) ≤ threshold b*sqrt n) ≤ 1/8 := by
  have hh := threshold_pos h.nonneg
  have hn := h.pos
  rw [← mul_le_mul_iff_left₀ (show 0 < threshold b*sqrt n by positivity),prob,← expect_mul_right]
  apply le_trans _ (h.profile_rate.trans (by unfold threshold;linarith [sqrt_nonneg (n:ℝ)]))
  apply expect_mono
  intro g
  unfold hit
  split
  · rename_i hx
    rw [one_mul]
    exact (lt_of_not_ge hx).le
  rw [zero_mul]
  exact discrepancy_nonneg _ _

end DegreeTest
end Visibility
