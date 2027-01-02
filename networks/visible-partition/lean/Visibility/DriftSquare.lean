module
public import Astra.Quadratic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Drift

variable {a u v d b x k : ℝ}

def coef (k : ℝ) := k^2 * (4*k+2)

theorem log_cost (hk : 1 ≤ k) (hx : 0 < x) (hu : x ≤ k) (hl : x⁻¹ ≤ k) :
    Real.log x ^ 2 ≤ coef k * Λ x := by
  have ha : |Real.log x| ≤ k * |x-1| := by
    apply abs_le.mpr
    constructor
    · have he := mul_le_mul_of_nonneg_left (neg_le_abs (x-1)) (inv_nonneg.mpr hx.le)
      have hf := mul_le_mul_of_nonneg_right hl (abs_nonneg (x-1))
      rw [neg_sub,mul_sub,mul_one,inv_mul_cancel₀ hx.ne'] at he
      linarith [Real.one_sub_inv_le_log_of_pos hx]
    · exact ((Real.log_le_sub_one_of_pos hx).trans (le_abs_self _)).trans
        (le_mul_of_one_le_left (abs_nonneg _) hk)
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,mul_pow,sq_abs] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (Λ_lower hx (by linarith : x ≤ 2*k))
    (sq_nonneg k)).trans_eq (mul_assoc _ _ _).symm)

def penalty (a d b : ℝ) := coef (b/d) / (a*d)

theorem penalty_pos (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) : 0 < penalty a d b := by
  unfold penalty coef; positivity

theorem absorb (ha : 0 < a) (hd : 0 < d) (hu : u ∈ Set.Icc d b)
    (hv : v ∈ Set.Icc d b) (e : ℝ) :
    (-a*u+e)*Real.log (u/v) - (-a*v)*(u/v-1) ≤ penalty a d b * e^2 := by
  have hp := hd.trans_le hu.1
  have hq := hd.trans_le hv.1
  have hc : 0 < coef (b/d) := by
    have hb := hp.trans_le hu.2
    unfold coef; positivity
  have hl := log_cost ((one_le_div hd).mpr (hu.1.trans hu.2)) (div_pos hp hq)
    (div_le_div₀ (hp.le.trans hu.2) hu.2 hd hv.1)
    (by rw [inv_div]; exact div_le_div₀ (hq.le.trans hv.2) hv.2 hd hu.1)
  have hL := Λ_nonneg (div_pos hp hq)
  have he : (-a*u+e)*Real.log (u/v) - (-a*v)*(u/v-1) =
      e*Real.log (u/v) - a*v*Λ (u/v) := by
    rw [Λ]
    field_simp
    ring
  rw [he]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv.1 ha.le) hL) _).trans ?_
  let C := coef (b/d)
  let t := Real.log (u/v)
  have hle : a*d*t^2 ≤ a*d*(C * Λ (u/v)) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hD := mul_pos ha hd
  rw [penalty,div_mul_eq_mul_div,le_div_iff₀ hD]
  apply (mul_le_mul_iff_right₀ hc).mp
  change C * ((e*t - a*d*Λ (u/v)) * (a*d)) ≤ C * (C*e^2)
  nlinarith only [mul_le_mul_of_nonneg_left hle hD.le,
    sq_nonneg (C*e - a*d*t),sq_nonneg (C*e+a*d*t),
    sq_nonneg (C*e),sq_nonneg (a*d*t)]

end Drift
end Visibility
