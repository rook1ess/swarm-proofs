module

public import Astra.WidthPrice

@[expose] public section
noncomputable section
namespace Astra.Width
open Real
variable {R K : ℝ} {j k : ℕ}
def wide (R : ℝ) := √(R*√R)
def toll (R K : ℝ) (j : ℕ) :=
  K*R*(price (√R) (R+j)+price (wide R) (R+j))
def slope (R : ℝ) (j : ℕ) :=
  R*(drop (√R) (R+j)+drop (wide R) (R+j))

theorem wide_pos (hR : 0 < R) : 0 < wide R := by unfold wide; positivity

theorem slope_pos (hR : 0 < R) (j : ℕ) : 0 < slope R j :=
  mul_pos hR (add_pos (drop_pos (sqrt_pos.mpr hR) (by positivity))
    (drop_pos (wide_pos hR) (by positivity)))

theorem toll_bound (hR : 0 < R) (hK : 0 ≤ K) (j : ℕ) :
    toll R K j ∈ Set.Icc (0:ℝ) (2*K*R) := by
  have h₁ := price_range (sqrt_pos.mpr hR) (R+j)
  have h₂ := price_range (wide_pos hR) (R+j)
  exact ⟨mul_nonneg (by positivity) (add_nonneg h₁.1 h₂.1),
    (mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2)
      (by positivity : 0 ≤ K*R)).trans_eq (by ring)⟩

theorem toll_step (hR : 1 ≤ R) (hK : 0 ≤ K) (j : ℕ) :
    K*slope R j/6 ≤ toll R K j-toll R K (j+1) := by
  have hp := zero_lt_one.trans_le hR
  have hh : 1 ≤ R+j := hR.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hv := mul_le_mul_of_nonneg_left (add_le_add (price_step (sqrt_pos.mpr hp) hh)
    (price_step (wide_pos hp) hh)) (mul_nonneg hK hp.le)
  rw [slope,toll,toll,Nat.cast_succ,← add_assoc R]
  linarith only [hv]

theorem toll_bend (hR : 0 < R) (hK : 0 ≤ K) (hj : 0 < j) (hk : 2*k ≤ j) :
    toll R K (j+k)-toll R K j + (toll R K (j-k)-toll R K j) ≤
      6*K*slope R j*k^2/j := by
  have hh : 2*(k:ℝ) ≤ j := by exact_mod_cast hk
  have hx : 0 < R+j := by positivity
  have he {d : ℝ} (hd : 0 < d) :
      price d (R+(j+k:ℕ))-price d (R+j)+(price d (R+(j-k:ℕ))-price d (R+j)) ≤
        6*drop d (R+j)*k^2/j := by
    rw [Nat.cast_add,Nat.cast_sub (by omega : k ≤ j)]
    have h₁ := price_deviation hd hx (y := R+(j+k)) (by linarith)
    have h₂ := price_deviation hd hx (y := R+(j-k)) (by linarith)
    apply le_trans _ (div_le_div_of_nonneg_left
      (show 0 ≤ 6*drop d (R+j)*k^2 by have := drop_pos hd hx; positivity)
      (by positivity : (0:ℝ) < j) (le_add_of_nonneg_left hR.le))
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hv := mul_le_mul_of_nonneg_left (add_le_add
    (he (sqrt_pos.mpr hR)) (he (wide_pos hR))) (mul_nonneg hK hR.le)
  unfold toll slope
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

end Astra.Width
