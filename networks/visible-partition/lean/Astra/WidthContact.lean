module

public import Astra.WidthGrid

@[expose] public section
noncomputable section
namespace Astra.Width
open Grid FiniteLaw

variable {R K r w B C : ℝ} {m j k : ℕ} [NeZero m] {f u v g p : ℕ → ℝ}

def bendCost (B C : ℝ) := 24*meanCost B C+7*C+2

/-- Scaled comparison inequalities only in the width coordinate. -/
structure Touch (m j : ℕ) [NeZero m] (u v p : ℕ → ℝ) (R K C : ℝ) : Prop where
  contact : ∀ i, u (2*i)-spline m v i-(p i+toll R K i) ≤
    u (2*j)-spline m v j-(p j+toll R K j)+1/R^2
  bend : ∀ l, 2*l ≤ j →
    p (j+l)-p j + (p (j-l)-p j) ≤ C*l^2/R^2

namespace Stride
variable (h : Stride R r w j k) (hm : j ≤ m)
    (hC : 0 < C) (hu : Shape u f B) (hv : Shape v g B)
    (hs : scatter g m j ≤ (C*w^4)^2)
    (hc : Touch m j u v p R K C)
    (hK : 0 ≤ K) (hb : K*slope R j ≤ C*(w^4+j/R^2))

include h hm hC hu hv hs hc hK hb in
theorem raw_span {l : ℕ} (hl : 0 < l) (hh : l ≤ 4*k) :
    span f l (2*j) ≤ bendCost B C*l*budget R w j := by
  have hj := h.jpos
  have hx : 2*l ≤ j := by have := h.range; omega
  have ht := zero_lt_one.trans_le h.root
  have ha := spline_contact m j hu hv (p := fun i => p i+toll R K i) hc.contact
    (show l ≤ j by omega)
  have h₁ := h.small_mean hm hv.toCurve hs hC (show 3*l+1 ≤ 13*k by have := h.positive;omega)
  have h₂ := hc.bend l hx
  have h₃ := toll_bend ht hK hj hx
  have h₄ : 6*K*slope R j*l^2/j ≤ 6*C*l^2*budget R w j := by
    apply le_trans _ (show 6*(C*(w^4+j/R^2))*l^2/j = _ from ?_).le
    · rw [mul_assoc 6 K];gcongr
    unfold budget
    field_simp
  have h₅ : 1/R^2 ≤ budget R w j := le_add_of_nonneg_left (by positivity)
  have h₆ : widthGap m g j (3*l+1) ≤ meanCost B C*(4*l)*budget R w j := by
    have hz := meanCost_pos ((hu.bounds 0).1.trans (hu.bounds 0).2) hC
    have hp := h.single.1
    apply h₁.trans
    have hi : ((3*l+1:ℕ):ℝ) ≤ 4*l := by exact_mod_cast (by omega : 3*l+1 ≤ 4*l)
    gcongr
  have h₇ : 1/R^2 ≤ (l:ℝ)^2*budget R w j := h₅.trans
    (le_mul_of_one_le_left h.single.1.le (one_le_pow₀ (by exact_mod_cast hl)))
  have h₈ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ C*l^2 by positivity)
  rw [← mul_div_assoc,mul_one] at h₈
  have hh' := mul_le_mul_of_nonneg_left h₆ (show (0:ℝ) ≤ 6*l by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ) by positivity)
  unfold bendCost
  linarith only [ha,h₂,h₃,h₄,hh',h₇,h₈]

end Stride
end Astra.Width
