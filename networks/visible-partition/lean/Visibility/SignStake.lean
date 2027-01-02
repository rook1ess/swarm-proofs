module
public import Visibility.NoisyBit
public import Visibility.BitMask

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

theorem log_floor (hu : |u| ≤ 1/2) :
    u - 2*u^2 ≤ log (1+u) := by
  have hl := (abs_le.mp hu).1
  have hp : 0 < 1+u := by linarith
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg u)]

def stake (β : ℝ) (x : Score n) (g : Graph n) (y : Bits n) :=
  ∑ i, log (1+β*(x g i).val*bitSign (y i))

theorem stake_cap (β : ℝ) (x : Score n) (g : Graph n) (i : Fin n) (y : Bool) :
    |β*(x g i).val*bitSign y| ≤ |β| := by
  rw [abs_mul,sign_abs,mul_one,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (score_le _ _ _)

theorem fair_product (hβ : |β| ≤ 1/2) (x : Score n) (g : Graph n) :
    (pi fun _ : Fin n => tilt 0).expect (fun y => exp (stake β x g y)) = 1 := by
  let F := fun i y => 1+β*(x g i).val*bitSign y
  have he (y : Bits n) : exp (stake β x g y) = ∏ i, F i (y i) := by
    rw [stake,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    have hs := (abs_le.mp ((stake_cap β x g i (y i)).trans hβ)).1
    exact exp_log (by linarith)
  simp only [he]
  rw [expect_pi_product (fun _ : Fin n => tilt 0) F]
  apply Finset.prod_eq_one
  intro i _
  simp only [F,expect_add,expect_const,expect_mul_left,tilt_sign (show |(0:ℝ)| ≤ 1/2 by norm_num),
    mul_zero,add_zero]

omit [Fintype L] in
theorem stake_floor (ha : Allowed α f) (hβ : |β| ≤ 1/2) (x : Score n) (z : Sample n L) :
    β*α*signedSum f x z - 2*n*β^2 ≤
      (((test ha).column n).kernel z.1).expect (stake β x z.2) := by
  have he (i : Fin n) :
      β*α*((x z.2 i).val*f (z.1 i)) - 2*β^2 ≤
      (tilt (α*f (z.1 i))).expect (fun y => log (1+β*(x z.2 i).val*bitSign y)) := by
    have hi (y : Bool) :
        β*(x z.2 i).val*bitSign y - 2*β^2 ≤ log (1+β*(x z.2 i).val*bitSign y) := by
      have hh := stake_cap β x z.2 i y
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (sq_le_sq.mpr hh) two_pos.le) _).trans
        (log_floor (hh.trans hβ))
    apply le_trans _ (expect_mono _ hi)
    rw [expect_sub,expect_mul_left,expect_const,tilt_sign (ha _)]
    exact le_of_eq (by ring)
  have hx (i : Fin n) : (((test ha).column n).kernel z.1).expect
      (fun y => log (1+β*(x z.2 i).val*bitSign (y i))) =
      (tilt (α*f (z.1 i))).expect (fun y => log (1+β*(x z.2 i).val*bitSign y)) :=
    coordinate (fun j => tilt (α*f (z.1 j))) i
      (fun y => log (1+β*(x z.2 i).val*bitSign y))
  unfold stake
  rw [expect_fintype_sum _ (fun i (y : Bits n) => log (1+β*(x z.2 i).val*bitSign (y i)))]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => (he i).trans_eq (hx i).symm)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,signedSum]
  exact le_of_eq (by ring)

end NoisyBit
end Visibility
