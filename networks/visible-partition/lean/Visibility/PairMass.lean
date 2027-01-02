module
public import Visibility.TypicalGuard
public import Visibility.MarkSum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] (M : Mother A)

def falling (l : ℕ) : ℝ := (l:ℝ)*(l-1:ℕ)
def pairMass (l : ℕ) := frequencies M.parent l * falling l / M.mean^2
def cycleMass (k : ℕ) := M.prior.expect (fun i => M.w i^2*pois (M.rate i) k)

theorem falling_nonneg (l : ℕ) : 0 ≤ falling l := by unfold falling;positivity
theorem falling_quad (l : ℕ) : falling l ≤ quad l := by
  have h : ((l-1:ℕ):ℝ) ≤ (l:ℝ) := by exact_mod_cast Nat.sub_le l 1
  unfold falling quad
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

theorem pair_nonneg (l : ℕ) : 0 ≤ M.pairMass l :=
  div_nonneg (mul_nonneg (M.frequency_pos _).le (falling_nonneg _)) (sq_nonneg _)

theorem pair_pos (k : ℕ) : 0 < M.pairMass (k+2) := by
  have := M.mean_pos
  exact div_pos (mul_pos (M.frequency_pos _) (by unfold falling;simp;positivity)) (by positivity)

theorem falling_pois (t : ℝ) (k : ℕ) :
    pois t (k+2)*falling (k+2) = t^2 * pois t k := by
  unfold falling
  rw [show k+2-1 = k+1 by omega]
  calc
    _ = (↑(k+1+1:ℕ)*pois t (k+1+1))*↑(k+1:ℕ) := by ring
    _ = _ := by rw [pois_next,mul_assoc,mul_comm (pois t (k+1)),pois_next];ring

theorem pair_shift (k : ℕ) : M.pairMass (k+2) = M.cycleMass k := by
  have := M.mean_pos
  rw [pairMass,frequency_parent,← expect_mul_right,← expect_div]
  apply expect_congr
  intro i
  rw [falling_pois,rate,mul_pow]
  field_simp

theorem pair_zero : M.pairMass 0 = 0 := by simp [pairMass,falling]
theorem pair_one : M.pairMass 1 = 0 := by simp [pairMass,falling]

theorem cycle_series :
    HasSum M.cycleMass (M.prior.expect (fun i => M.w i^2)) := by
  apply expect_series
  intro i
  simpa only [mul_one] using (pois_total (M.rate i)).mul_left (M.w i^2)

theorem pair_series :
    HasSum M.pairMass (M.prior.expect (fun i => M.w i^2)) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [pair_shift,Finset.sum_range_succ,Finset.sum_range_zero,pair_zero,pair_one,
    add_zero,sub_zero]
  exact M.cycle_series

end Mother
end Visibility
