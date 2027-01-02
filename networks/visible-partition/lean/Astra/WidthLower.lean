module

public import Astra.WidthBarrier

@[expose] public section
noncomputable section
namespace Astra.Width
open Real
variable {R p q d x : ℝ} {j : ℕ}

theorem drop_lower (hd : 0 < d) (hx : 0 < x) (hp : 0 ≤ p) (hh : x ≤ 2*p^2)
    (hu : p ≤ q) (hv : d ≤ q) :
    d ≤ 18*p*q^2*drop d x := by
  have hq := hd.trans_le hv
  have ht : √x ≤ 2*p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hx.le]
    nlinarith
  have hn : √x*(d+√x)^2 ≤ 18*p*q^2 :=
    (mul_le_mul ht (pow_le_pow_left₀ (by positivity : 0 ≤ d+√x)
      (show d+√x ≤ 3*q by linarith) 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  unfold drop
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm d]
  exact mul_le_mul_of_nonneg_right hn hd.le

theorem early (hR : 0 < R) (hj : (j:ℝ) ≤ R) :
    1 ≤ 18*slope R j := by
  have hh := drop_lower (sqrt_pos.mpr hR) (by positivity : 0 < R+j) (sqrt_nonneg R)
    (by rw [sq_sqrt hR.le]; linarith) le_rfl le_rfl
  rw [sq_sqrt hR.le] at hh
  have hd := drop_pos (wide_pos hR) (by positivity : 0 < R+j)
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hR)
  unfold slope
  linarith only [hh,mul_nonneg (mul_nonneg hR.le (sqrt_nonneg R)) hd.le]

theorem long (hR : 0 < R) (hj : R ≤ (j:ℝ)) :
    R*√R ≤ 18*slope R j*j*√j := by
  have hh := drop_lower (sqrt_pos.mpr hR) (by positivity : 0 < R+j) (sqrt_nonneg (j:ℝ))
    (by rw [sq_sqrt (Nat.cast_nonneg _)]; linarith) le_rfl (sqrt_le_sqrt hj)
  rw [sq_sqrt (Nat.cast_nonneg _)] at hh
  have hd := drop_pos (wide_pos hR) (by positivity : 0 < R+j)
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left hh hR.le,mul_nonneg
    (show 0 ≤ R*j*√j by positivity) hd.le]

theorem middle (hR : 0 < R) (hj : R ≤ (j:ℝ)) (hk : (j:ℝ) ≤ R*√R) :
    √(√R) ≤ 18*slope R j*√j := by
  have hv := wide_pos hR
  have he : (wide R)^2 = R*√R := sq_sqrt (by positivity)
  have hh := drop_lower hv (by positivity : 0 < R+j) (sqrt_nonneg (j:ℝ))
    (by rw [sq_sqrt (Nat.cast_nonneg _)];linarith) (sqrt_le_sqrt hk) le_rfl
  change wide R ≤ 18*√j*(wide R)^2*drop (wide R) (R+j) at hh
  have hd := drop_pos (sqrt_pos.mpr hR) (by positivity : 0 < R+j)
  have hr := sqrt_pos.mpr hR
  have hi : √(√R)*√R = wide R := by
    rw [wide,sqrt_mul hR.le,mul_comm]
  rw [he] at hh
  apply le_of_mul_le_mul_right _ hr
  rw [hi,slope]
  linarith only [hh,mul_nonneg (show 0 ≤ R*√j*√R by positivity) hd.le]

end Astra.Width
