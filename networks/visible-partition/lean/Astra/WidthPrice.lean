module

public import Astra.GridBack

@[expose] public section
noncomputable section
namespace Astra.Width
open Real

def price (d x : ℝ) := d/(d+√x)
def drop (d x : ℝ) := d/(√x*(d+√x)^2)
variable {d x y r : ℝ}

theorem price_range (hd : 0 < d) (x : ℝ) : price d x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg hd.le (by positivity),(div_le_one (by positivity : 0 < d+√x)).mpr
    (le_add_of_nonneg_right (sqrt_nonneg x))⟩

theorem drop_pos (hd : 0 < d) (hx : 0 < x) : 0 < drop d x := by
  unfold drop; positivity

theorem price_step (hd : 0 < d) (hx : 1 ≤ x) :
    drop d x/6 ≤ price d x-price d (x+1) := by
  have hp : 0 < x := by linarith
  have hq : 0 < √x := by positivity
  have hr : 0 < √(x+1) := by positivity
  have he : (√(x+1)-√x)*(√(x+1)+√x) = 1 := by
    nlinarith only [sq_sqrt hp.le,sq_sqrt (show 0 ≤ x+1 by positivity)]
  have hb : √(x+1) ≤ 2*√x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp.le,sq_sqrt (by positivity)]
    linarith
  have hh : price d x-price d (x+1) = d/((d+√x)*(d+√(x+1))*(√(x+1)+√x)) := by
    rw [eq_div_iff (by positivity)]
    unfold price
    field_simp
    linarith only [he]
  rw [hh,drop,div_div]
  apply div_le_div_of_nonneg_left hd.le (by positivity)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left
    (show d+√(x+1) ≤ 2*(d+√x) by linarith) (by positivity : 0 ≤ d+√x))
    (show √(x+1)+√x ≤ 3*√x by linarith) (by positivity) (by positivity)).trans_eq (by ring)

theorem price_deviation (hd : 0 < d) (hx : 0 < x) (hy : x ≤ 2*y) :
    price d y-price d x+drop d x/2*(y-x) ≤ 3*drop d x*(y-x)^2/x := by
  have hp : 0 < y := by linarith
  have hs : 0 < √x := by positivity
  have ht : 0 < √y := by positivity
  have h₁ := sq_sqrt hx.le
  have h₂ := sq_sqrt hp.le
  have he : price d y-price d x+drop d x/2*(y-x) =
      drop d x*(√y-√x)^2*(1/2+√x/(d+√y)) := by
    unfold price drop
    generalize hv : √x = u at *
    generalize hw : √y = v at *
    rw [← h₁,← h₂]
    field_simp
    ring
  have hv : 1/2+√x/(d+√y) ≤ 3 := by
    have hb : √x ≤ 2*√y := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,h₁,h₂]; linarith
    have hh : √x/(d+√y) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hh : (√y-√x)^2 ≤ (y-x)^2/x := by
    rw [le_div_iff₀ hx,show y-x = (√y-√x)*(√y+√x) by nlinarith only [h₁,h₂],mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hs ht]) (sq_nonneg _)
  have hd' := drop_pos hd hx
  rw [he]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hh hd'.le) hv
    (by positivity) (by positivity)).trans_eq (by ring)

end Astra.Width
