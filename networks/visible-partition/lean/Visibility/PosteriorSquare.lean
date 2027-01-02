module
public import Visibility.SidePosterior

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

theorem tangent_square {x y z h c : ℝ} (hc : 0 ≤ c) (hy : c ≤ y) (hz : |z| ≤ 1) :
    c*(2*h*z-x*z^2) ≤ 2*h^2+(x-y)^2 := by
  have hv : z^2 ≤ 1 := by simpa using sq_le_sq.mpr (hz.trans (le_abs_self (1:ℝ)))
  linarith only [sq_nonneg (2*h-c*z),sq_nonneg ((x-y)*z+c*z),
    mul_le_of_le_one_right (sq_nonneg (x-y)) hv,sq_nonneg (x-y),
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hy)) (sq_nonneg z)]

theorem recover_square {x y z c : ℝ} (hc : 0 ≤ c) (hy : c ≤ y) (hz : |z| ≤ 1) :
    c^2*z^2 ≤ 2*c*x*z^2+(x-y)^2 := by
  have hv : z^2 ≤ 1 := by simpa using sq_le_sq.mpr (hz.trans (le_abs_self (1:ℝ)))
  linarith only [sq_nonneg ((x-y)*z+c*z),mul_le_of_le_one_right (sq_nonneg (x-y)) hv,
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hy)) (sq_nonneg z)]

omit [DecidableEq L] in
theorem score_square {w x y h : L → ℝ} {c R z : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hc : 0 ≤ c) (hy : ∀ a, c ≤ y a) (hz : |z| ≤ 1)
    (hx : R = ∑ a, w a*x a) (hh : R*z = ∑ a, w a*h a) :
    c*(R*z^2) ≤ ∑ a, w a*(2*h a^2+(x a-y a)^2) := by
  calc
    _ = c*(2*(R*z)*z-R*z^2) := by ring
    _ = ∑ a, w a * (c*(2*h a*z-x a*z^2)) := by
      rw [hh,hx]
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (tangent_square hc (hy a) hz) (hw a)

omit [DecidableEq L] in
theorem integrate_square {x y h : L → ℝ} {c R : ℝ} {z : Y → ℝ} {p : FiniteLaw Y}
    (hc : 0 ≤ c) (hy : ∀ a, c ≤ y a) (hz : ∀ s, |z s| ≤ 1)
    (hx : ∀ s, R*p.weight s = ∑ a, (W.kernel a).weight s*x a)
    (hh : ∀ s, R*p.weight s*z s = ∑ a, (W.kernel a).weight s*h a) :
    c*(R*p.expect (fun s => z s ^ 2)) ≤ ∑ a, (2*h a^2+(x a-y a)^2) := by
  rw [expect,Finset.mul_sum,Finset.mul_sum]
  refine le_trans (b := ∑ s, ∑ a, (W.kernel a).weight s * (2*h a^2+(x a-y a)^2)) ?_ ?_
  · apply Finset.sum_le_sum
    intro s _
    rw [← mul_assoc R]
    exact score_square (fun a => (W.kernel a).nonneg s) hc hy (hz s) (hx s) (hh s)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,FiniteLaw.total,one_mul,le_refl]

end Side
end Visibility
