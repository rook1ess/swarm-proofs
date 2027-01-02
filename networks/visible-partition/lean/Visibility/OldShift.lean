module
public import Visibility.MessageShift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Astra.Binary
namespace Grow
variable {n : ℕ} {b t : ℝ}

def envelope (t b : ℝ) (y : Obs (Fin n)) :=
  ∏ i, if y i then t/n*b else 1

theorem envelope_pos (sm : Small (t/n) b) (y : Obs (Fin n)) : 0 ≤ envelope t b y :=
  Finset.prod_nonneg fun i _ => by split; exact (mul_pos sm.pos sm.hpos).le; exact zero_le_one

theorem envelope_le (hn : 0 < (n:ℝ)) (sm : Small (t/n) b) :
    (∑ y : Obs (Fin n), envelope t b y) ≤ exp (t*b) := by
  let f := fun (_ : Fin n) (i : Bool) => if i then t/n*b else 1
  change (∑ y : Obs (Fin n), ∏ i, f i (y i)) ≤ _
  rw [← Fintype.prod_sum]
  have h (i) : ∑ j, f i j = t/n*b+1 := by simp [f]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hp := mul_pos sm.pos sm.hpos
  apply (pow_le_pow_left₀ (by positivity) (add_one_le_exp (t/n*b)) n).trans_eq
  rw [← exp_nat_mul]
  congr 1
  field_simp

end Grow

namespace SBM
open Grow Pin
variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n]
    (M : SBM L) {t b : ℝ}

omit [DecidableEq L] [NeZero n] in
theorem envelope_bound (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (x : Labels n L) (y : Obs (Fin n)) :
    (M.updateOld t x).weight y ≤ envelope t b y := by
  apply le_trans _ (M.prior.expect_const _).le
  apply expect_mono
  intro a
  change (∏ i, (coin (t/n*M.kernel a (x i))).weight (y i)) ≤ _
  apply Finset.prod_le_prod₀ (fun _ _ => nonneg _ _)
  intro i _
  have hv := M.fan_valid sm hu a x i
  simp only [coin,clip_eq hv.1.le hv.2.le]
  split
  · exact mul_le_mul_of_nonneg_left (hu _ _) sm.pos.le
  · exact sub_le_self _ hv.1.le

def shift (t : ℝ) (Q : FiniteLaw (Labels n L)) :=
  (M.birth t Q).expect fun y =>
    moveCost (uniform (Fin n)) (labelsAt n) Q (Q.posterior (M.updateOld t) y)

theorem shift_bound (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) :
    M.shift t Q ≤ exp (t*b) * Fintype.card L *
      √(defect (uniform (Fin n)) (labelsAt n) Q) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [shift,← M.update_output]
  apply (mean_shift _ _ _ _ (envelope t b) (envelope_pos sm) (M.envelope_bound sm hu)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (envelope_le hn sm)
    (Nat.cast_nonneg _)) (sqrt_nonneg _)

theorem mean_old_shift (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (m : ℕ) :
    M.graphEval (n := n) t m (M.shift t) ≤ exp (t*b) * Fintype.card L *
      √((Fintype.card L:ℝ)/√m) := by
  apply (sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel t) m
    (F := M.shift t) (G := fun Q => exp (t*b)*Fintype.card L *
      √(defect (uniform (Fin n)) (labelsAt n) Q)) (M.shift_bound sm hu)).trans
  rw [Pin.sample_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (((M.iid n).output (M.channel t)).expect_const _).le
  exact expect_mono _ fun _ => pinned_defect _ _ _ m

end SBM
end Visibility
