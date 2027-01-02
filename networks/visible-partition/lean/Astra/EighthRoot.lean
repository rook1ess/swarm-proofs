module

public import Astra.Parameters
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Astra.Ramp

open Real
variable {U E A B X Y Z : ℝ}

theorem normalize (hE : 0 < E) (hU : E ≤ U) :
    ∃ w : ℝ, w ∈ Set.Ioc (0:ℝ) 1 ∧ E = U*w^8 := by
  have hp := hE.trans_le hU
  have hh := div_pos hE hp
  have he := (div_le_one hp).mpr hU
  have hs {x : ℝ} (h : x ≤ 1) : √x ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h
  refine ⟨√(√(√(E/U))),⟨by positivity,hs (hs (hs he))⟩,?_⟩
  rw [show 8 = 2*2*2 by decide,pow_mul _ (2*2),pow_mul _ 2,
    sq_sqrt (sqrt_nonneg _),sq_sqrt (sqrt_nonneg _),sq_sqrt hh.le,mul_div_cancel₀ _ hp.ne']

theorem simple_sqrt (hA : 0 ≤ A) (hX : 0 ≤ X) (he : E ≤ A*X^2) :
    √E ≤ (A+1)*X := by
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow]
  exact ⟨by positivity,he.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg A]) (sq_nonneg _))⟩

theorem quadratic (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (he : E ≤ B*X^2) (hz : 0 ≤ Z) (hu : Z ≤ B*X)
    (hy : Y^2 ≤ A*(E+Z^2)) : Y ≤ (A*(B+B^2)+1)*X := by
  apply (le_abs_self Y).trans
  rw [← sqrt_sq_eq_abs]
  apply simple_sqrt (by positivity) hX
  rw [mul_assoc,add_mul,← mul_pow]
  exact hy.trans (mul_le_mul_of_nonneg_left
    (add_le_add he (pow_le_pow_left₀ hz hu 2)) hA)

end Astra.Ramp
