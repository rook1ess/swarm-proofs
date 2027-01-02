module

public import Astra.WidthAverage

@[expose] public section
noncomputable section
namespace Astra.Width
open Grid FiniteLaw

def rawFee (B C : ℝ) := 4*bendCost B C+64*(bendCost B C)^2
def smoothFee (B C : ℝ) := 4*meanCost B C+squareCost B C

theorem bendCost_pos {B C : ℝ} (hb : 0 ≤ B) (hc : 0 < C) : 0 < bendCost B C := by
  have := meanCost_pos hb hc
  unfold bendCost; positivity

theorem rawFee_pos {B C : ℝ} (hb : 0 ≤ B) (hc : 0 < C) : 0 < rawFee B C := by
  have := bendCost_pos hb hc
  unfold rawFee; positivity

theorem smoothFee_pos {B C : ℝ} (hb : 0 ≤ B) (hc : 0 < C) : 0 < smoothFee B C := by
  have := meanCost_pos hb hc
  have := squareCost_pos B hc
  unfold smoothFee; positivity

namespace Stride
variable {R K r w B C D : ℝ} {m j k : ℕ} [NeZero m] {f u v g p : ℕ → ℝ}
    (h : Stride R r w j k) (hm : j ≤ m) (hC : 0 < C) (hD : 0 ≤ D)
    (hu : Shape u f B) (hv : Shape v g B)
    (hs : scatter g m j ≤ (C*w^4)^2)
    (hc : Touch m j u v p R K C)
    (hK : 0 ≤ K) (hb : K*slope R j ≤ C*(w^4+j/R^2))

include h hm hC hD hu hv hs hc hK hb in
theorem raw_bill :
    cost R D k f (2*j) ≤ billFactor D (rawFee B C)*r*w^8 := by
  have hB := (hu.bounds 0).1.trans (hu.bounds 0).2
  have hj := h.positive
  have hx := h.single.1
  have hr := h.small.1
  have hw := h.size.1
  have hg := bendCost_pos hB hC
  have ha := (rawFee_pos hB hC).le
  have h₁ : span f 2 (2*j) ≤ rawFee B C*budget R w j := by
    apply (h.raw_span hm hC hu hv hs hc hK hb (by decide : 0 < 2) (by omega)).trans
    apply mul_le_mul_of_nonneg_right _ hx.le
    rw [rawFee,Nat.cast_ofNat]
    nlinarith
  have h₂ := h.raw_span hm hC hu hv hs hc hK hb (by omega : 0 < 4*k) le_rfl
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  have h₃ : span f (4*k) (2*j) ≤ rawFee B C*k*budget R w j := by
    apply h₂.trans
    rw [rawFee]
    linarith only [show 0 ≤ (bendCost B C)^2*k*budget R w j by positivity]
  have h₄ : span f (4*k) (2*j)^2 ≤ rawFee B C*r*w^8 := by
    have he : span f (4*k) (2*j) ≤ 8*bendCost B C*r^2*w^5 := by
      linarith only [h₂,mul_le_mul_of_nonneg_left h.scaled hg.le]
    apply (pow_le_pow_left₀ (hu.toCurve.span_pos _ _) he 2).trans
    rw [rawFee]
    have hh : r^4*w^10 ≤ r*w^8 := mul_le_mul (h.rpow_le (by decide))
      (pow_le_pow_of_le_one hw.le h.size.2 (by decide)) (by positivity) hr.le
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (bendCost B C)),
      show 0 ≤ bendCost B C*r*w^8 by positivity]
  rw [cost,bill,mul_pow (k:ℝ)]
  apply (add_le_add (add_le_add h.bias_le (h.sqrt_le ha h₁))
    (mul_le_mul_of_nonneg_left (h.per_step ha h₃ h₄) hD)).trans_eq
  unfold billFactor
  ring

include h hm hC hD hs in
theorem smooth_bill (hg : Curve g B) :
    av m (fun z => cost R D k g (index m j z)) ≤ billFactor D (smoothFee B C)*r*w^8 := by
  have hB := (hg.bounds 0).1.trans (hg.bounds 0).2
  have hj := h.positive
  have hx := h.single.1
  have hr := h.small.1
  have hw := h.size.1
  have ha := (smoothFee_pos hB hC).le
  have hu := meanCost_pos hB hC
  have ht := squareCost_pos B hC
  apply h.bill_average (law m) (fun z => span g 2 (index m j z.val))
    (fun z => span g (4*k) (index m j z.val)) hD ha (fun _ => hg.span_pos _ _)
  · apply (h.small_mean hm hg hs hC (show 2 ≤ 13*k by omega)).trans
    apply mul_le_mul_of_nonneg_right _ hx.le
    rw [smoothFee,Nat.cast_ofNat]
    linarith
  · apply (h.small_mean hm hg hs hC (show 4*k ≤ 13*k by omega)).trans
    rw [smoothFee,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [show 0 ≤ squareCost B C*k*budget R w j by positivity]
  · apply (h.small_square hm hg hs).trans
    rw [smoothFee]
    linarith only [show 0 ≤ meanCost B C*r*w^8 by positivity]

end Stride
end Astra.Width
