module
public import Visibility.DirectionAngle

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A} {n m : ℕ} {D : ℝ} {d : Profile n}

theorem overlap_eq (M : Mother A) (R S : Hidden A) (d : Profile n) :
    Quadrature.overlap d (M.localRates R n d) (M.localRates S n d) =
      ∑ i, M.directionTest R S (d i) := by
  apply Finset.sum_congr rfl
  intro i _
  unfold directionTest localRates falling
  ring

theorem typical_angle (ht : M.typical D n m d) (R S : Hidden A) :
    Quadrature.overlap d (M.localRates R n d) (M.localRates S n d) ≤
      n*M.mean^2*M.gram R S + tol D*sqrt n := by
  have he := discrepancy_le M.parent d zero_le_one (f := M.directionTest R S)
    (by simpa only [one_mul] using M.direction_quad R S)
  rw [one_mul] at he
  have hh : n*M.mean^2*M.gram R S = n*target M.parent (M.directionTest R S) := by
    have := M.mean_pos
    rw [gram]
    field_simp
  rw [overlap_eq,hh]
  linarith only [(abs_le.mp (he.trans ht.2)).2]

def shiftSize (M : Mother A) (D : ℝ) := 8*tol D / M.mean^2
def discount (M : Mother A) (D : ℝ) (n : ℕ) := M.shiftSize D/sqrt n

theorem shiftSize_pos (M : Mother A) (D : ℝ) : 0 < M.shiftSize D :=
  div_pos (mul_pos (by norm_num) (tol_pos D)) (pow_pos M.mean_pos _)

theorem discount_small (M : Mother A) (D : ℝ) :
    ∀ᶠ n in atTop, M.discount D n ∈ Set.Ioc (0:ℝ) (1/2) := by
  have hh : Tendsto (M.discount D) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  exact ⟨div_pos (M.shiftSize_pos D) (sqrt_pos.mpr (Nat.cast_pos.mpr hp)),le_of_lt hn⟩

theorem discount_pays (h : M.Large D n) (ha : M.ample D n) (ht : M.typical D n m d) :
    2*(tol D*sqrt n) ≤ 2*m*(M.discount D n / 2) := by
  have hp := M.mean_pos
  have hs := sqrt_pos.mpr h.pos
  have hv : 0 < M.discount D n := div_pos (M.shiftSize_pos D) hs
  apply le_trans _ (mul_le_mul_of_nonneg_right (count_low ha ht) (half_pos hv).le)
  apply le_of_eq
  rw [discount,shiftSize]
  field_simp
  rw [sq_sqrt h.pos.le]
  ring

end Mother
end Visibility
