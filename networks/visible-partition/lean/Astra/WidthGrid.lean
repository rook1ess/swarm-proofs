module

public import Astra.WidthBounds

@[expose] public section
noncomputable section
namespace Astra.Width
open Grid FiniteLaw

def meanCost (B C : ℝ) := 3072*(48*C+2304*B)
def squareCost (B C : ℝ) := 2048*(C^2+2304*12^8*B^2)

variable {R r w B C : ℝ} {m j k : ℕ} [NeZero m] {g : ℕ → ℝ}

theorem meanCost_pos (hB : 0 ≤ B) (hC : 0 < C) : 0 < meanCost B C := by
  unfold meanCost; positivity

theorem squareCost_pos (B : ℝ) (hC : 0 < C) : 0 < squareCost B C := by
  unfold squareCost; positivity

namespace Stride
variable (h : Stride R r w j k)
    (hm : j ≤ m) (hg : Curve g B) (hv : scatter g m j ≤ (C*w^4)^2)

include h
theorem small_step {l : ℕ} (hl : l ≤ 13*k) : 3*l ≤ j ∧ 3*(l:ℝ)/j ≤ w := by
  have hr := h.small
  have hh : 39*r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
  have hw := h.size.1
  have hj := h.jpos
  have he : 3*(l:ℝ) ≤ 39*k := by exact_mod_cast (by omega : 3*l ≤ 39*k)
  refine ⟨by have := h.range; omega,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [he,h.first,mul_le_mul_of_nonneg_right hh (show 0 ≤ w*j by positivity)]

include hm hg hv in
theorem small_mean (hC : 0 < C) {l : ℕ} (hl : l ≤ 13*k) :
    widthGap m g j l ≤ meanCost B C*l*budget R w j := by
  have hb := (hg.bounds 0).1.trans (hg.bounds 0).2
  have hs := h.small_step hl
  have ht := hg.span_mean h.jpos hm (by positivity : 0 ≤ C*w^4) hv hs.1
  have hh := h.jpos
  have hd := pow_le_pow_left₀ (show 0 ≤ 3*(l:ℝ)/j by positivity) hs.2 4
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/R^2))
    (mul_nonneg (meanCost_pos hb hC).le (Nat.cast_nonneg (α := ℝ) l)))
  apply le_trans (b := 1024*(3*l/j)*(48*(C*w^4)+2304*w^4*B))
  · gcongr
  unfold meanCost; exact le_of_eq (by ring)

include hm hg hv in
theorem small_square :
    av m (fun z => span g (4*k) (index m j z)^2) ≤ squareCost B C*r*w^8 := by
  have hr := h.small.1
  have ht := h.small.2
  have hw := h.size.1
  have hj := h.jpos
  have hk : 3*(4*k) ≤ j := by have := h.range;omega
  have ha : 3*((4*k:ℕ):ℝ)/j/r ≤ 12*r*w := by
    rw [div_le_iff₀ hr,div_le_iff₀ (by positivity : 0 < (j:ℝ)),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h.first]
  have hh := hg.span_square h.jpos hm hv hk (show r ∈ Set.Ioc (0:ℝ) 1 from ⟨hr,by linarith⟩)
  have he : (3*((4*k:ℕ):ℝ)/j/r)^8 ≤ 12^8*r*w^8 := by
    apply (pow_le_pow_left₀ (by positivity) ha 8).trans
    rw [mul_pow,mul_pow]
    have hu := pow_le_of_le_one hr.le (by linarith : r ≤ 1) (by decide : 8 ≠ 0)
    gcongr
  apply hh.trans
  unfold squareCost
  have hi := mul_le_mul_of_nonneg_right he (sq_nonneg B)
  linarith only [hi]

end Stride
end Astra.Width
