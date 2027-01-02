module
public import Visibility.NetworkDrift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

variable {a b : ℝ}

theorem log_square {x K : ℝ} (hx : 0 < x) (hu : x ≤ K) :
    x*(log x)^2 ≤ 4*(1+K)*Λ x := by
  let y := √x
  have hy : 0 < y := sqrt_pos.mpr hx
  have he : x = y^2 := (sq_sqrt hx.le).symm
  have h : x*(log x)^2 = 4*(y*log y)^2 := by
    rw [he,log_pow];push_cast;ring
  rw [h]
  have hd : (y-1)^2 ≤ Λ x := Λ_sqrt hx
  have hk := hx.trans_le hu
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total y 1 with hl|hl
  · have hp : 1-y*1 ≥ -(y*log y) := by
      have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hy) hy.le
      rw [mul_sub,mul_inv_cancel₀ hy.ne'] at hh;linarith
    have hn := mul_nonpos_of_nonneg_of_nonpos hy.le (log_nonpos hy.le hl)
    apply le_trans _ (le_mul_of_one_le_left (Λ_nonneg hx) (le_add_of_nonneg_right hk.le))
    apply le_trans _ hd
    rw [← neg_sq (y*log y),← neg_sq (y-1)]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hn) (by linarith only [hp]) _
  · rw [mul_pow,← he]
    have hh := (pow_le_pow_left₀ (log_nonneg hl) (log_le_sub_one_of_pos hy) 2).trans hd
    exact mul_le_mul (hu.trans (le_add_of_nonneg_left zero_le_one)) hh
      (sq_nonneg _) (by positivity)

theorem joint_ratio (y : Y) (z : Z) :
    joint P W V y z / separate P W V y z =
    ((P.posterior V.kernel z).output W.kernel).weight y / (P.output W.kernel).weight y := by
  rw [joint,separate,W.split_output,path_swap]
  dsimp only
  rw [mul_comm ((P.output W.kernel).weight y),mul_div_mul_left _ _ (V.output_pos P z).ne']

theorem ratio_box (ha : 0 < a) (h : Band W a b) (y : Y) (z : Z) :
    joint P W V y z / separate P W V y z ≤ b/a := by
  rw [joint_ratio,← intensity_mean,← intensity_mean,mul_div_mul_left _ _ (W.full y).ne']
  have hx := Classical.choice (inhabited P)
  have hb := ha.trans_le ((h y hx).1.trans (h y hx).2)
  have hl := (P.expect_const _).symm.le.trans (P.expect_mono fun x => (h y x).1)
  exact (div_le_div_of_nonneg_right
    ((expect_mono _ fun x => (h y x).2).trans_eq (expect_const _ _)) (ha.le.trans hl)).trans
      (div_le_div_of_nonneg_left hb.le ha hl)

theorem response_relative (y : Y) (z : Z) :
    response P W V y z - V.score P z =
      log (joint P W V y z/separate P W V y z) := by
  have hj : 0 < joint P W V y z := (W.append V).output_pos P (y,z)
  have hw := W.output_pos P y
  have hv := V.output_pos P z
  rw [response_log,Side.score,log_div hv.ne' (V.full _).ne',
    separate,log_div hj.ne' (mul_pos hw hv).ne',joint,log_mul hw.ne' hv.ne']
  ring

end MarkFlow
end Visibility
