module
public import Visibility.TernaryPower
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
variable {a b c u x y z : ℝ} {l : ℕ}

theorem split_center (h : |u| ≤ a) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ b+c = 1 ∧ (b-c)*a = u := by
  rcases (abs_nonneg u).trans h |>.eq_or_lt with he|he
  · exact ⟨1,0,zero_le_one,le_rfl,add_zero _,by
      have hu := abs_nonpos_iff.mp (h.trans_eq he.symm)
      simp [he.symm,hu]⟩
  obtain ⟨hl,hr⟩ := abs_le.mp h
  refine ⟨(a+u)/(2*a),(a-u)/(2*a),div_nonneg (by linarith) (by positivity),
    div_nonneg (by linarith) (by positivity),?_,?_⟩ <;> field_simp <;> ring

theorem norm_moment (hl : 2 ≤ l) {w : ℂ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b+c = 1)
    (hw : ‖w‖^2 ≤ b*x^2+c*y^2) :
    ‖w‖^l ≤ b*|x|^l+c*|y|^l := by
  have hi : (2:ℝ) ≤ l := by exact_mod_cast hl
  have h := (convexOn_rpow (show 1 ≤ (1/2:ℝ)*l by linarith)).2
    (Set.mem_Ici.mpr (sq_nonneg x)) (Set.mem_Ici.mpr (sq_nonneg y)) hb hc hs
  simp only [smul_eq_mul] at h
  rw [Real.rpow_mul_natCast (by positivity),Real.rpow_mul_natCast (sq_nonneg x),
    Real.rpow_mul_natCast (sq_nonneg y),← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs] at h
  refine (pow_le_pow_left₀ (norm_nonneg w) ?_ _).trans h
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  exact hw

def plane (u v : ℝ) : ℂ := u + v*Complex.I

theorem plane_norm (u v : ℝ) : ‖plane u v‖^2 = u^2+v^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [plane,sq]

theorem shift_bound (hl : 2 ≤ l) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b+c=1)
    (he : (b-c)*a = u) (hv : u^2+x^2 ≤ a^2) (z : ℝ) :
    ‖plane (u+z) x‖^l ≤ b*|a+z|^l + c*|a-z|^l := by
  apply norm_moment hl hb hc hs
  rw [plane_norm]
  linarith only [hv,congrArg (fun s => s*(a^2+z^2)) hs,
    congrArg (fun s => 2*s*z) he]

theorem two_shifts (hl : 2 ≤ l) (hx : u^2+x^2 ≤ a^2) (hy : u^2+y^2 ≤ a^2)
    (ha : 0 ≤ a) (z : ℝ) :
    ‖plane (u+z) x‖^l + ‖plane (u-z) y‖^l ≤ |a+z|^l + |a-z|^l := by
  have hu : |u| ≤ a := by
    rw [← sq_le_sq₀ (abs_nonneg _) ha,sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hx
  obtain ⟨b,c,hb,hc,hs,he⟩ := split_center hu
  have h₁ := shift_bound hl hb hc hs he hx z
  have h₂ := shift_bound hl hb hc hs he hy (-z)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_neg_eq_add] at h₂
  linarith only [h₁,h₂,congrArg (fun s => s*(|a+z|^l + |a-z|^l)) hs]

end Quadrature
end Visibility
