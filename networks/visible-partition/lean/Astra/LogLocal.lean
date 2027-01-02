module

public import Astra.Quadratic

@[expose] public section
noncomputable section
namespace Astra

theorem log_first_order {x : ℝ} (hx : -(1/2) ≤ x) :
    |Real.log (1+x)-x| ≤ 2*x^2 := by
  have hp : 0 < 1+x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  have he : 1-(1+x)⁻¹-x = -x^2/(1+x) := by field_simp; ring
  have hh : -(2*x^2) ≤ -x^2/(1+x) := by
    rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hp,sq_nonneg x]⟩

/-- Cubic error expressed relative to the quadratic term, including x=0. -/
theorem Λ_third_order {x : ℝ} (hx : -(1/2) ≤ x) :
    |Λ (1+x)-x^2/2| ≤ 2*|x| * x^2 := by
  let f := fun r : ℝ => Λ (1+r*x)-(r*x)^2/2
  let g := fun r : ℝ => (Real.log (1+r*x)-r*x)*x
  have hl (r : ℝ) (h : r ∈ Set.Icc (0:ℝ) 1) : -(1/2) ≤ r*x := by
    linarith [h.2,mul_le_mul_of_nonneg_left hx h.1]
  have hd (r : ℝ) (h : r ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g r) r := by
    have ha := (hasDerivAt_id' r).mul_const x
    have hb := (deriv_Λ (show 0 < 1+r*x by linarith [hl r h])).comp r (ha.const_add 1)
    convert hb.sub ((ha.pow 2).div_const 2) using 1 <;> try rfl
    unfold g
    ring
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  have hz : f 0 = 0 := by simp [f,Λ]
  simp only [hz,sub_zero,div_one,f,one_mul] at he
  rw [← he]
  unfold g
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (log_first_order (hl r (Set.Ioo_subset_Icc_self hr)))
    (abs_nonneg x)).trans ?_
  rw [mul_pow]
  have hh : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
  linarith [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg x) (abs_nonneg x))]

end Astra
