module

public import Astra.WidthScale

@[expose] public section
noncomputable section
namespace Astra.Width
open Real
variable {R r w : ℝ} {j k : ℕ}

structure Stride (R r w : ℝ) (j k : ℕ) : Prop extends Scale R (r^4) w j where
  small : r ∈ Set.Ioc (0:ℝ) (1/100)
  positive : 0 < k
  first : (k:ℝ) ≤ r^2*w*j
  second : (k:ℝ) ≤ r^2*w*(R^2*w^4)
  enough : r^2*w*min (j:ℝ) (R^2*w^4) ≤ 2*k

theorem choose_stride (h : Scale R (r^4) w j) (hr : r ∈ Set.Ioc (0:ℝ) (1/100)) :
    ∃ k : ℕ, Stride R r w j k := by
  have hv := h.size.1
  have hx := hr.1
  have hp := zero_lt_one.trans_le h.root
  have hm : r^4 ≤ r^2 := pow_le_pow_of_le_one hx.le (by linarith [hr.2]) (by decide)
  have ha : 1 ≤ r^2*w*j := by
    apply h.inverse.trans
    have hh := pow_le_pow_of_le_one hv.le h.size.2 (show 1 ≤ 12 by decide)
    rw [pow_one] at hh
    gcongr
  have hb : 1 ≤ r^2*w*(R^2*w^4) := by
    have he := one_le_mul_of_one_le_of_one_le h.bias h.bias
    apply he.trans
    calc
      _ = r^8*w^16*R^2 := by ring
      _ ≤ r^2*w^5*R^2 := by
        have hq := pow_le_pow_of_le_one hx.le (by linarith [hr.2]) (show 2 ≤ 8 by decide)
        have hw := pow_le_pow_of_le_one hv.le h.size.2 (show 5 ≤ 16 by decide)
        gcongr
      _ = _ := by ring
  let a := r^2*w*min (j:ℝ) (R^2*w^4)
  have he : a = min (r^2*w*j) (r^2*w*(R^2*w^4)) := mul_min_of_nonneg _ _ (by positivity)
  have hf : 1 ≤ a := by rw [he]; exact le_min ha hb
  have hg : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using hf)
  have ht := Nat.floor_le (zero_le_one.trans hf)
  refine ⟨⌊a⌋₊,h,hr,hg,ht.trans (he.le.trans (min_le_left _ _)),
    ht.trans (he.le.trans (min_le_right _ _)),?_⟩
  change a ≤ _
  have hi : 1 ≤ (⌊a⌋₊:ℝ) := by exact_mod_cast hg
  linarith [Nat.lt_floor_add_one a]

namespace Stride
variable (h : Stride R r w j k)

include h
theorem jpos : 0 < j := by
  have he := zero_lt_one.trans_le (h.root.trans h.start)
  exact_mod_cast he

theorem range : 100*k ≤ j := by
  have hr := h.small
  have hh : 100*(r^2*w) ≤ 1 := by
    have hu := mul_le_of_le_one_right (sq_nonneg r) h.size.2
    nlinarith [hr.1,hr.2]
  have hp := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) j)
  have : 100*(k:ℝ) ≤ j := by linarith only [h.first,hp]
  exact_mod_cast this

theorem choose_lower : r^2*w*j ≤ 2*k ∨ r^2*w*(R^2*w^4) ≤ 2*k := by
  have := h.size.1
  have he := h.enough
  rwa [mul_min_of_nonneg _ _ (by positivity),min_le_iff] at he

end Stride
end Astra.Width
