module
public import Visibility.ScoreRisk

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

theorem joint_noise (h : ScoreRisk W B) (x : X) (k : ℕ) :
    ((copies W k).kernel x).expect (fun z => innovations W x k P z ^ 2) ≤ k*B := by
  change (pi fun _ : Fin k => W.kernel x).expect _ ≤ _
  induction k generalizing P with
  | zero => simp [innovations]
  | succ k ih =>
    rw [expect_cons,swap_expect]
    simp only [innovations_cons,add_sq,expect_add,expect_const,expect_mul_left,
      innovations_mean,mul_zero,add_zero]
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*B) B]
    exact add_le_add (step_risk P W h x)
      ((expect_mono _ fun y => ih (P.posterior W.kernel y)).trans_eq ((W.kernel x).expect_const _))

theorem final_noise (h : ScoreRisk W B) (k : ℕ) :
    (P.output (copies W k).kernel).expect (fun z => finalError P W k z ^ 2) ≤ k*B := by
  apply (expect_mono _ fun z => sq_expect_le_expect_sq (P.posterior (copies W k).kernel z)
    (fun x => innovations W x k P z)).trans
  rw [P.disintegrate (copies W k).kernel (fun x z => innovations W x k P z ^ 2)]
  exact (P.expect_mono fun x => joint_noise P W h x k).trans_eq (P.expect_const _)

theorem score_losses (h : ScoreRisk V B) (k : ℕ) (c : ℝ) :
    condition (later W V k).kernel (fun Q => (max (c-k*V.info Q) 0)^2) P ≤
      2*costMoment P W V k c+2*(k*B) := by
  let A := copies V k
  have he (Q : FiniteLaw X) :
      condition A.kernel (fun R => (max (c-k*V.info R) 0)^2) Q ≤
      2*blockLoss Q V k c+2*(k*B) := by
    have hh (z) : A.score Q z - k*V.info (Q.posterior A.kernel z) ≤ finalError Q V k z :=
      terminal_score Q V _ k z
    apply (expect_mono (Q.output A.kernel) fun z => negative_part (hh z) c).trans
    rw [expect_add,expect_mul_left,expect_mul_left]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (final_noise Q V h k) zero_le_two)
  have ht := expect_mono (P.output W.kernel) fun y => he (P.posterior W.kernel y)
  rw [expect_add,expect_const,expect_mul_left] at ht
  rw [later,Side.append_condition];exact ht

theorem score_sandwich (h : ScoreRisk V B) (k : ℕ) (m : ℝ) :
    (k:ℝ)^2*probeRisk P (later W V k) V m ≤
      costMoment P (later W V k) V k (k*m) + (2*costMoment P W V k (k*m)+2*(k*B)) := by
  rw [probeRisk,condition,← expect_mul_left]
  simp only [halves,expect_add]
  exact add_le_add (expect_mono _ fun _ => forward_loss _ V _ _) (score_losses P W V h k (k*m))

end MarkFlow
end Visibility
