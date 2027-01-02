module

public import Astra.Parameters

@[expose] public section
noncomputable section
namespace Astra.Ramp

def cost (D x : ℝ) := D*(max 0 x)^2
def rate (D x : ℝ) := 2*D*max 0 x

variable {D x y n : ℝ}

theorem lower (hD : 0 ≤ D) (x y : ℝ) :
    cost D x + rate D x*(y-x) ≤ cost D y := by
  unfold cost rate
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx]; simpa using mul_nonneg hD (sq_nonneg (max 0 y))
  rw [max_eq_right hx]
  rcases le_total y 0 with hy | hy
  · rw [max_eq_left hy]
    linarith only [mul_nonneg hD (sq_nonneg x),mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hD hx) hy]
  rw [max_eq_right hy]
  linarith only [mul_nonneg hD (sq_nonneg (x-y))]

theorem upper (hD : 0 ≤ D) (x y : ℝ) :
    cost D y ≤ cost D x + rate D x*(y-x) + D*(y-x)^2 := by
  unfold cost rate
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx]
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add]
    apply mul_le_mul_of_nonneg_left _ hD
    rw [sq_le_sq,abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((show y ≤ y-x by linarith).trans (le_abs_self _))
  rw [max_eq_right hx]
  have hh : (max 0 y)^2 ≤ y^2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _))
  linarith only [mul_le_mul_of_nonneg_left hh hD]

theorem advance (hD : 0 ≤ D) (hn : 0 < n) (x u : ℝ) :
    n*cost D (x+u/n) - n*cost D x ≤ rate D x*u + D*u^2/n := by
  have hh := mul_le_mul_of_nonneg_left (upper hD x (x+u/n)) hn.le
  rw [add_sub_cancel_left] at hh
  apply (sub_le_sub hh (le_refl (n*cost D x))).trans
  apply le_of_eq
  field_simp
  ring

theorem retreat (hD : 0 ≤ D) (x : ℝ) {t u : ℝ}
    (hu : u ≤ t) (he : t-y/(4*D+1) ≤ u) :
    (t-u)*(2*rate D x-y) ≤ cost D x-cost D (x-2*(t-u)) := by
  have hi := upper hD x (x-2*(t-u))
  rw [sub_sub_cancel_left] at hi
  have hh := (le_div_iff₀ (by positivity : 0 < 4*D+1)).mp (show t-u ≤ y/(4*D+1) by linarith)
  linarith only [hi,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu),sq_nonneg (t-u)]

end Astra.Ramp
