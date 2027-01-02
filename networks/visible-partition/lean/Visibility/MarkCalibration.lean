module
public import Visibility.BalancedNoisy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

theorem calibration {m x y c : ℝ} (hm : 0 < m)
    (hx : x ∈ Set.Icc m (4*m)) (hy : y ∈ Set.Icc m (4*m))
    (he : x-y=m*c) :
    m*c^2 ≤ 40*(y*Λ (x/y)) ∧ y*Λ (x/y) ≤ m*c^2 := by
  have hp := hm.trans_le hy.1
  have hr := div_pos (hm.trans_le hx.1) hp
  have hu : x/y ≤ 2*2 := (div_le_iff₀ hp).mpr (by linarith [hx.2,hy.1])
  have eq : m*(m*c^2) = y^2*(x/y-1)^2 := by
    rw [← mul_pow,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one,he];ring
  constructor
  · apply le_of_mul_le_mul_left _ hm
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (Λ_lower hr hu) (sq_nonneg y)).trans
    calc
      _ = y*10*(y*Λ (x/y)) := by ring
      _ ≤ 4*m*10*(y*Λ (x/y)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hy.2 (by norm_num)) (mul_nonneg hp.le (Λ_nonneg hr))
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hm
    rw [eq]
    calc
      _ ≤ y*(y*Λ (x/y)) := mul_le_mul_of_nonneg_right hy.1 (mul_nonneg hp.le (Λ_nonneg hr))
      _ ≤ _ := by rw [← mul_assoc,← sq]; exact mul_le_mul_of_nonneg_left (Λ_upper hr) (sq_nonneg _)

theorem product_range {m x y : ℝ} (hm : 0 < m)
    (hx : x ∈ Set.Icc m (2*m)) (hy : y ∈ Set.Icc m (2*m)) :
    x*y ∈ Set.Icc (m^2) (4*m^2) :=
  ⟨by rw [sq]; exact mul_le_mul hx.1 hy.1 hm.le (hm.trans_le hx.1).le,
    (mul_le_mul hx.2 hy.2 (hm.trans_le hy.1).le (by positivity)).trans_eq (by ring)⟩

variable [Nonempty L] [DecidableEq L] (u v : X → L)

theorem joint_range (a b : L) :
    joint P (along noisy u) (along noisy v) a b ∈ Set.Icc (scale L^2) (4*scale L^2) := by
  have h (x) := product_range (scale_pos L) (noisy_range u x a) (noisy_range v x b)
  exact ⟨(P.expect_const _).symm.le.trans (P.expect_mono fun x => (h x).1),
    (P.expect_mono fun x => (h x).2).trans_eq (P.expect_const _)⟩

theorem noisy_calibration (a b : L) :
    scale L^2 * P.covariance (indic u a) (indic v b)^2 ≤
      40*contribution P (along noisy u) (along noisy v) a b ∧
    contribution P (along noisy u) (along noisy v) a b ≤
      scale L^2 * P.covariance (indic u a) (indic v b)^2 :=
  calibration (sq_pos_of_pos (scale_pos L)) (joint_range P u v a b)
    (product_range (scale_pos L) (noisy_expected P u a) (noisy_expected P v b))
    (noisy_difference P u v a b)

end MarkFlow
end Visibility
