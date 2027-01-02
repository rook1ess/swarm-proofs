module
public import Visibility.EntropyCubic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b x y z δ : ℝ}


theorem KL_ratio (hx : 0 < x) (hy : 0 < y) :
    intensityKL x y = y * Λ (x/y) := by
  rw [intensityKL,Λ,log_div hx.ne' hy.ne']
  field_simp

theorem KL_nonneg (hx : 0 < x) (hy : 0 < y) : 0 ≤ intensityKL x y := by
  rw [KL_ratio hx hy]
  exact mul_nonneg hy.le (Λ_nonneg (div_pos hx hy))

theorem KL_quadratic (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ b) (hy' : y ≤ b) :
    (x-y)^2 ≤ 6*b*intensityKL x y := by
  have hp := div_pos hx hy
  have hl := Λ_lower hp (h := x/y) (by linarith)
  calc
    (x-y)^2 = (x/y-1)^2*y^2 := by field_simp
    _ ≤ ((4*(x/y)+2)*Λ (x/y))*y^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg y)
    _ = (4*x+2*y)*intensityKL x y := by rw [KL_ratio hx hy];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (KL_nonneg hx hy)

theorem KL_upper (hx : 0 < x) (hy : 0 < y) : intensityKL x y ≤ (x-y)^2/y := by
  rw [KL_ratio hx hy]
  apply (mul_le_mul_of_nonneg_left (Λ_upper (div_pos hx hy)) hy.le).trans_eq
  field_simp

theorem cubic_loss (hd : 0 < d) (hx : x ∈ Set.Icc d b) (hy : y ∈ Set.Icc d b)
    (hδ : |x-y| ≤ δ) :
    |trapezoid x y| ≤ (6*b/d^2*δ)*intensityKL x y := by
  apply (trapezoid_bound hd hx.1 hy.1).trans
  calc
    _ = |x-y| *(x-y)^2/d^2 := by rw [pow_succ, sq_abs,mul_comm]
    _ ≤ δ * (6*b*intensityKL x y) / d^2 :=
      div_le_div_of_nonneg_right (mul_le_mul hδ
        (KL_quadratic (hd.trans_le hx.1) (hd.trans_le hy.1) hx.2 hy.2)
        (sq_nonneg _) ((abs_nonneg _).trans hδ)) (sq_nonneg _)
    _ = _ := by ring

end Walk
end Visibility
