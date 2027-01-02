module
public import Visibility.ComplexPower
public import Visibility.TernaryLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature

def spinForm (u x y z : ℝ) (p : Spin × Spin) :=
  plane (u+z*(sign p.1*sign p.2)) (x*sign p.1+y*sign p.2)

variable {r s a : ℝ} {l : ℕ}
theorem spin_mean (hr : active r) (hs : active s) (u x y z : ℝ) :
    avg (twins r s) (spinForm u x y z) = (u:ℂ) := by
  have H (i j : Spin) : spinForm u x y z (i,j) =
      ((u:ℂ)+x*Complex.I*(sign i:ℂ))+
        ((y:ℂ)*Complex.I+z*(sign i:ℂ))*(sign j:ℂ) := by
    simp only [spinForm,plane,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  rw [twins,avg_bind]
  simp only [H,avg_add,avg_const,avg_mul,sign_centered hs,sign_centered hr,mul_zero,add_zero]

theorem plane_bound {u x : ℝ} (ha : 0 ≤ a) (hx : u^2+x^2 ≤ a^2) (l : ℕ) :
    ‖plane u x‖^l ≤ a^l := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) ha,plane_norm]
  exact hx

theorem spin_bound (hr : active r) (hs : active s) (hl : 2 ≤ l) (ha : 0 ≤ a)
    {u x y : ℝ} (he : u^2+2*x^2+2*y^2 ≤ a^2) (z : ℝ) :
    (twins r s).expect (fun p => ‖spinForm u x y z p‖^l) ≤ signMoment (r*s) a z l := by
  have hr' := hr.zero
  have hs' := hs.zero
  have h₁ := sub_nonneg.mpr hr.one
  have h₂ := sub_nonneg.mpr hs.one
  have h0 := plane_bound ha (show u^2+(0:ℝ)^2 ≤ a^2 by nlinarith) l
  have hx := plane_bound ha (show u^2+x^2 ≤ a^2 by nlinarith) l
  have hx' := plane_bound ha (show u^2+(-x)^2 ≤ a^2 by nlinarith) l
  have hy := plane_bound ha (show u^2+y^2 ≤ a^2 by nlinarith) l
  have hy' := plane_bound ha (show u^2+(-y)^2 ≤ a^2 by nlinarith) l
  have hp := two_shifts hl (show u^2+(x+y)^2 ≤ a^2 by nlinarith [sq_nonneg (x-y)])
    (show u^2+(x + -y)^2 ≤ a^2 by nlinarith [sq_nonneg (x+y)]) ha z
  have hm := two_shifts hl (show u^2+(-x + -y)^2 ≤ a^2 by nlinarith [sq_nonneg (x-y)])
    (show u^2+(-x+y)^2 ≤ a^2 by nlinarith [sq_nonneg (x+y)]) ha z
  rw [twins_mean hr hs,signMoment]
  simp only [spinForm,sign,↓reduceIte,Bool.false_eq_true,mul_zero,mul_one,
    mul_neg,neg_neg,zero_add,add_zero,← sub_eq_add_neg,sub_zero,zero_sub] at *
  have h0' := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h0 h₂) (mul_le_mul_of_nonneg_left
      (add_le_add hy hy') (show 0 ≤ s/2 by positivity))) h₁
  have hx'' := mul_le_mul_of_nonneg_left (add_le_add hx hx') (show 0 ≤ r/2*(1-s) by positivity)
  have hp' := mul_le_mul_of_nonneg_left (add_le_add hp hm) (show 0 ≤ r*s/4 by positivity)
  linarith only [h0',hx'',hp']

def energy (u x y z : ℝ) (l : ℕ) (r s : ℝ) :=
  (u^2+2*x^2+2*y^2) + (l-1:ℕ)*(r*s)*z^2

theorem energy_low (hr : active r) (hs : active s) (u x y z : ℝ) (l : ℕ) :
    u^2+2*x^2+2*y^2 ≤ energy u x y z l r s := by
  have := hr.zero
  have := hs.zero
  unfold energy
  exact le_add_of_nonneg_right (by positivity)

theorem spin_norm (hr : active r) (hs : active s) (u x y z : ℝ) (l : ℕ) :
    ‖avg (twins r s) (fun p => spinForm u x y z p ^ l)‖ ≤
      Real.sqrt (energy u x y z l r s)^l := by
  have hh := energy_low hr hs u x y z l
  have hh' : 0 ≤ energy u x y z l r s := le_trans (by positivity) hh
  by_cases h : 2 ≤ l
  · refine (avg_norm _ _).trans ?_
    simp only [norm_pow]
    let a := Real.sqrt (u^2+2*x^2+2*y^2)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have he : a^2 = u^2+2*x^2+2*y^2 := Real.sq_sqrt (by positivity)
    exact (spin_bound hr hs h ha he.ge z).trans
      ((ternary_power (hr.joint hs) ha z h).trans_eq (by rw [he];rfl))
  rcases (by omega : l=0 ∨ l=1) with h'|h'
  · simp [h',avg_const]
  simp only [h',pow_one,spin_mean hr hs,Complex.norm_real,Real.norm_eq_abs]
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs,Real.sq_sqrt (by rwa [h'] at hh')]
  rw [h'] at hh
  nlinarith

end Quadrature
end Visibility
