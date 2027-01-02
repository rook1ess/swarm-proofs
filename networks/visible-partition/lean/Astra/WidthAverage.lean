module

public import Astra.RateBill

@[expose] public section
noncomputable section
namespace Astra.Width
open Real Grid FiniteLaw

def billFactor (C A : ℝ) := 1+√(2*A)+C*(5*A+2)
theorem billFactor_pos {C A : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) : 0 < billFactor C A := by
  unfold billFactor; positivity

namespace Stride
variable {R r w C A : ℝ} {j k : ℕ} (h : Stride R r w j k)

include h

theorem rpow_le {l : ℕ} (hl : 0 < l) : r^l ≤ r :=
  pow_le_of_le_one h.small.1.le (by linarith [h.small.2]) hl.ne'

theorem bias_le : 1/R^2 ≤ r*w^8 := by
  have hr := zero_lt_one.trans_le h.root
  exact (div_le_div_of_nonneg_left zero_le_one hr (by nlinarith [h.root] : R ≤ R^2)).trans
    (h.inv_root.trans (mul_le_mul_of_nonneg_right (h.rpow_le (by decide)) (by positivity)))

theorem sqrt_le (ha : 0 ≤ A) {a : ℝ} (hx : a ≤ A*budget R w j) :
    √a ≤ √(2*A)*r*w^8 := by
  have hr := h.small.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt', mul_pow,mul_pow _ r,Real.sq_sqrt (by positivity : 0 ≤ 2*A)]
  have hv := hx.trans (mul_le_mul_of_nonneg_left h.single.2 ha)
  apply max_le
  · have he : r^4 ≤ r^2 := pow_le_pow_of_le_one hr.le (by linarith [h.small.2]) (by decide)
    linarith only [hv,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ A*w^16)]
  · positivity

theorem per_step (ha : 0 ≤ A) {b v : ℝ} (hb : b ≤ A*k*budget R w j)
    (hv : v ≤ A*r*w^8) :
    (R^2*b+k+(k:ℝ)^2*v)/k^2 ≤ (5*A+2)*r*w^8 := by
  have hk := h.positive
  have hr := h.small.1
  have hp := h.rpow_le (by decide : 0 < 2)
  have hx : R^2*b ≤ 4*A*k^2*r*w^8 := by
    have hi := mul_le_mul_of_nonneg_left h.stride_curve (show 0 ≤ A*k by positivity)
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*A*k^2*w^8 by positivity)
    linarith only [hh,hi,mul_le_mul_of_nonneg_left hb (sq_nonneg R)]
  have hy : (k:ℝ) ≤ 2*k^2*r*w^8 := by
    linarith only [mul_le_mul_of_nonneg_left h.stride_base (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*k^2*w^8 by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hx,hy,mul_le_mul_of_nonneg_left hv (sq_nonneg (k:ℝ))]

theorem bill_average {I : Type} [Fintype I] (p : FiniteLaw I) (a b : I → ℝ)
    (hc : 0 ≤ C) (ha : 0 ≤ A) (hp : ∀ i, 0 ≤ a i)
    (hm : p.expect a ≤ A*budget R w j) (hn : p.expect b ≤ A*k*budget R w j)
    (hv : p.expect (fun i => b i^2) ≤ A*r*w^8) :
    p.expect (fun i => bill R C k (a i) (b i)) ≤ billFactor C A*r*w^8 := by
  simp only [bill,mul_pow (k:ℝ),expect_add,expect_const,expect_mul_left,expect_div]
  apply (add_le_add (add_le_add h.bias_le ((p.expect_sqrt_le a hp).trans (h.sqrt_le ha hm)))
    (mul_le_mul_of_nonneg_left (h.per_step ha hn hv) hc)).trans_eq
  unfold billFactor
  ring

end Stride
end Astra.Width
