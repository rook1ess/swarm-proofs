module

public import Astra.WidthStride

@[expose] public section
noncomputable section
namespace Astra.Width
open Real

def budget (R w : ℝ) (j : ℕ) := w^4/j+1/R^2

namespace Stride
variable {R r w : ℝ} {j k : ℕ} (h : Stride R r w j k)

include h

theorem inv_root : 1/R ≤ r^4*w^8 :=
  (div_le_iff₀ (zero_lt_one.trans_le h.root)).mpr h.bias

theorem inv_width : 1/(j:ℝ) ≤ r^4*w^12 :=
  (div_le_iff₀ (zero_lt_one.trans_le (h.root.trans h.start))).mpr h.inverse

theorem single : 0 < budget R w j ∧ budget R w j ≤ 2*r^4*w^16 := by
  have hp := zero_lt_one.trans_le h.root
  have ht := h.size.1
  have hr := h.small.1
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1/R) h.inv_root 2
  rw [div_pow,one_pow,mul_pow,← pow_mul,← pow_mul] at he
  have hu := he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr.le (by linarith [h.small.2]) (by decide : 4 ≤ 4*2))
    (by positivity))
  unfold budget
  refine ⟨by positivity,?_⟩
  have hh := mul_le_mul_of_nonneg_left h.inv_width (pow_nonneg ht.le 4)
  rw [← mul_div_assoc,mul_one] at hh
  linarith only [hu,hh]

theorem scaled : k*budget R w j ≤ 2*r^2*w^5 := by
  have hp := zero_lt_one.trans_le h.root
  have hj := h.jpos
  have ha : (k:ℝ)*(w^4/j) ≤ r^2*w^5 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h.first (by positivity : 0 ≤ w^4)).trans_eq (by ring)
  have hb : (k:ℝ)*(1/R^2) ≤ r^2*w^5 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact h.second.trans_eq (by ring)
  rw [budget,mul_add];linarith only [ha,hb]

theorem stride_base : 1 ≤ 2*k*r^2*w^8 := by
  have hr := h.small.1
  have hw := h.size.1
  have hp := zero_lt_one.trans_le h.root
  have hh := h.choose_lower
  rcases hh with ha|ha
  · calc
      _ ≤ r^4*w^12*j := h.inverse
      _ ≤ r^4*w^9*j := by
        have hv := pow_le_pow_of_le_one hw.le h.size.2 (by decide : 9 ≤ 12)
        gcongr
      _ = r^2*w*j*r^2*w^8 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (r^4*w^8*R)^2 := one_le_pow₀ h.bias
      _ = r^8*w^16*R^2 := by ring
      _ ≤ r^4*w^13*R^2 := by
        have hv := pow_le_pow_of_le_one hw.le h.size.2 (by decide : 13 ≤ 16)
        have hu := pow_le_pow_of_le_one hr.le (by linarith [h.small.2]) (by decide : 4 ≤ 8)
        gcongr
      _ = r^2*w*(R^2*w^4)*r^2*w^8 := by ring
      _ ≤ _ := by gcongr

theorem stride_curve : R^2*budget R w j ≤ 4*k*r^2*w^8 := by
  have hr := h.small.1
  have hw := h.size.1
  have hp := zero_lt_one.trans_le h.root
  have hj := h.jpos
  have hh : R^2*(w^4/j) ≤ 2*k*r^2*w^8 := by
    rcases h.choose_lower with ha|ha
    · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      have hi := mul_le_mul_of_nonneg_right h.ratio (show 0 ≤ w^4 by positivity)
      linarith only [hi,mul_le_mul_of_nonneg_right ha (show 0 ≤ r^2*w^8*j by positivity)]
    · calc
        _ = R^2*w^4*(1/j) := by ring
        _ ≤ R^2*w^4*(r^4*w^12) := by gcongr; exact h.inv_width
        _ = r^4*w^16*R^2 := by ring
        _ ≤ r^4*w^13*R^2 := by
          have hv := pow_le_pow_of_le_one hw.le h.size.2 (by decide : 13 ≤ 16)
          gcongr
        _ = r^2*w*(R^2*w^4)*r^2*w^8 := by ring
        _ ≤ _ := by gcongr
  rw [budget,mul_add,mul_div_cancel₀ _ (by positivity : R^2 ≠ 0)]
  linarith only [hh,h.stride_base]

end Stride
end Astra.Width
