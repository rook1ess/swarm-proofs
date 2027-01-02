module

public import Astra.CavityResidual

@[expose] public section
noncomputable section
namespace Astra.Binary
open Real FiniteLaw

theorem idle_log {x : ℝ} (_hx : 0 ≤ x) (hy : x ≤ 1/2) :
    log (1-x) ∈ Set.Icc (-x-2*x^2) (-x) := by
  have hp : 0 < 1-x := by linarith
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos hp),by linarith [log_le_sub_one_of_pos hp]⟩
  rw [le_sub_iff_add_le,← le_sub_iff_add_le',inv_le_iff_one_le_mul₀ hp]
  nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

def idleDiff (t w : ℝ) := log (1-t)-log (1-t*w)

variable {t h w : ℝ} (s : Small t h) (hw : w ∈ Set.Ioc 0 h)

include s hw in
theorem idle_linear :
    |idleDiff t w-t*(w-1)| ≤ 2*(t*h)^2 ∧ |idleDiff t w| ≤ 2*(t*h) := by
  have ht := (idle_log s.pos.le s.half)
  have ht' := idle_log (mul_pos s.pos hw.1).le (s.bound hw.2)
  have hf := mul_pos s.pos hw.1
  have hz := mul_le_mul_of_nonneg_left hw.2 s.pos.le
  have hm := le_mul_of_one_le_right s.pos.le s.top
  have hh : (t*w)^2 ≤ (t*h)^2 := by gcongr
  have hi : t^2 ≤ (t*h)^2 := by gcongr; exact s.pos.le
  have hv : 2*(t*h)^2 ≤ t*h := by nlinarith [s.sparse]
  unfold idleDiff
  constructor <;> rw [abs_le] <;> constructor <;> linarith [ht.1,ht.2,ht'.1,ht'.2,s.pos]

theorem exp_difference {x M : ℝ} (hx : |x| ≤ M) :
    |exp x-1| ≤ exp M * |x| := by
  have hv := le_trans (le_abs_self x) hx
  have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at ha
  rw [abs_le]
  constructor
  · have hh := le_mul_of_one_le_left (abs_nonneg x) (one_le_exp (le_trans (abs_nonneg x) hx))
    linarith [add_one_le_exp x,neg_le_abs x]
  · have he := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hv) (abs_nonneg x)
    linarith [mul_le_mul_of_nonneg_left (le_abs_self x) (exp_pos x).le]

end Astra.Binary
