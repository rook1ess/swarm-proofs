module
public import Visibility.ListForecast

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Real
variable {L : Type*} [Fintype L] {t b : ℝ}

def cavityError (t b : ℝ) (q m n : ℕ) :=
  (2*t^2*b^2 + t*b + 1)/n + (2*t*b)/√n + √((q:ℝ)/√m)

theorem cavityError_nonneg (ht : 0 ≤ t) (hb : 0 ≤ b) (q m n : ℕ) :
    0 ≤ cavityError t b q m n := by unfold cavityError; positivity

theorem star_bound (ht : 0 ≤ t) (hb : 0 ≤ b) (m n k : ℕ) :
    starError (L := L) t b m n k ≤
      exp t * (4*b)^k * cavityError t b (Fintype.card L) m n := by
  have h₁ : 1 ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
  have hk : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (@Nat.lt_two_pow_self k).le
  have h₂ := hk.trans (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 4 by norm_num) k)
  have h₃ : (k:ℝ)^2 ≤ (4:ℝ)^k := by
    apply (pow_le_pow_left₀ (by positivity) hk 2).trans_eq
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  have h₄ : 2*t^2*b^2+k*t*b+(k:ℝ)^2 ≤ 4^k*(2*t^2*b^2+t*b+1) := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*t^2*b^2 by positivity),
      mul_le_mul_of_nonneg_right h₂ (show 0 ≤ t*b by positivity)]
  have ha := div_le_div_of_nonneg_right h₄ (Nat.cast_nonneg (α := ℝ) n)
  have hc := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*t*b/√n by positivity)
  have hd := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg ((Fintype.card L:ℝ)/√m))
  have he := mul_le_mul_of_nonneg_left (add_le_add ha (add_le_add hc hd))
    (show 0 ≤ exp t * b^k by positivity)
  unfold starError predictionError listError cavityError
  rw [mul_pow]
  convert he using 1 <;> ring

theorem weighted_majorant (t b c R : ℝ) :
    HasSum (fun k => pois t k * c^k * (exp t * (4*b)^k * R))
      (exp (t*c*4*b)*R) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (t*c*4*b)).mul_right R
  rw [← Real.exp_eq_exp_ℝ] at hs
  convert hs using 1
  funext k
  simp only [pois,mul_pow,exp_neg]
  field_simp

end SBM
end Visibility
