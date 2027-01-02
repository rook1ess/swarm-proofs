module
public import Visibility.CommonMass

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

variable [Nonempty X] (Q : FiniteLaw X)

theorem root_log {r : ℝ} (hr : 0 < r) : r*(log r)^2 ≤ 4*(r-1)^2 := by
  let y := √r
  have hy := sqrt_pos.mpr hr
  have he : r = y^2 := (sq_sqrt hr.le).symm
  have h : r*(log r)^2 = 4*(y*log y)^2 := by rw [he,log_pow];push_cast;ring
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sq_le_sq.mpr
  rcases le_total y 1 with hl|hl
  · have hp := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hy) hy.le
    rw [mul_sub,mul_inv_cancel₀ hy.ne'] at hp
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy.le (log_nonpos hy.le hl))]
    apply le_trans _ (neg_le_abs _)
    nlinarith only [hp,he,mul_nonneg hy.le (sub_nonneg.mpr hl)]
  · rw [abs_of_nonneg (mul_nonneg hy.le (log_nonneg hl))]
    apply le_trans _ (le_abs_self _)
    nlinarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hy) hy.le,he,hl]

theorem ratio_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*log (x/y)^2 ≤ 4*((x-y)^2/y) := by
  have hh := mul_le_mul_of_nonneg_left (root_log (div_pos hx hy)) hy.le
  rw [← mul_assoc,mul_div_cancel₀ _ hy.ne',div_sub_one hy.ne'] at hh
  exact hh.trans_eq (by field_simp)

def distanceSq := ∑ x, (Q.weight x-P.weight x)^2

omit [Nonempty X] in
theorem mixture_sq (y : Y) :
    ((Q.output W.kernel).weight y-(P.output W.kernel).weight y)^2 ≤
      distanceSq P Q * ∑ a, (W.kernel a).weight y ^ 2 := by
  change ((∑ x, Q.weight x * (W.kernel x).weight y) -
    (∑ x, P.weight x * (W.kernel x).weight y))^2 ≤ _
  simp only [← Finset.sum_sub_distrib,← sub_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem predictive_square (h : MomentBound W C) :
    (Q.output W.kernel).expect (fun y =>
      log ((Q.output W.kernel).weight y/(P.output W.kernel).weight y)^2) ≤
    4*((Fintype.card X:ℝ)^2*C)*distanceSq P Q := by
  have hd : 0 ≤ distanceSq P Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (y) :
      (Q.output W.kernel).weight y*log ((Q.output W.kernel).weight y/(P.output W.kernel).weight y)^2 ≤
      4*distanceSq P Q * ∑ a, (W.kernel a).weight y ^ 2/floorWeight W y := by
    apply (ratio_sq (W.output_pos Q y) (W.output_pos P y)).trans
    rw [mul_assoc,← Finset.sum_div,← mul_div_assoc (distanceSq P Q)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (div_le_div_of_nonneg_right (mixture_sq P W Q y) (W.output_pos P y).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hd (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (floor_positive W y) (floor_lower P W y))
  apply (Finset.sum_le_sum (s := Finset.univ) fun y _ => he y).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => weighted_moment W h x)
    (by positivity : 0 ≤ 4*distanceSq P Q)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

end MarkFlow
end Visibility
