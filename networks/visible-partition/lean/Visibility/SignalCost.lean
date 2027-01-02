module
public import Visibility.BirthLogSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open MarkFlow Visibility.Star
variable (P Q : FiniteLaw L) {C : ℝ}

def divergenceAt (a : L) := KL (W.kernel a) W.base
def informativeness := P.expect fun a => KL (W.kernel a) (P.output W.kernel)

omit [DecidableEq L] in
theorem signal_decomp :
    P.expect W.divergenceAt - W.info P = W.informativeness P :=
  mix_increment _ _ _ W.positive W.full

omit [DecidableEq L] in
theorem signal_range :
    W.informativeness P ∈ Set.Icc (0:ℝ) (Fintype.card L) := by
  rw [← W.signal_decomp]
  exact mix_bound _ _ _ W.positive W.full

omit [DecidableEq L] in
theorem signal_tangent :
    W.informativeness P ≤ P.expect (fun a => KL (W.kernel a) (Q.output W.kernel)) := by
  have he := mix_increment P W.kernel (Q.output W.kernel) W.positive (W.output_pos Q)
  rw [informativeness,← he]
  exact sub_le_self _ (kl_nonneg (W.output_pos P) (W.output_pos Q))

omit [DecidableEq L] in
theorem conditional_kl (h : MomentBound W C) (a : L) :
    KL (W.kernel a) (Q.output W.kernel) ≤ Fintype.card L*C := by
  let _ : Nonempty L := ⟨a⟩
  apply le_trans _ (weighted_moment W h a)
  apply Finset.sum_le_sum
  intro y _
  have hp := W.positive a y
  have ho := W.output_pos Q y
  have hi := (log_le_sub_one_of_pos (div_pos hp ho)).trans (sub_le_self _ zero_le_one)
  rw [sq,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hi.trans (div_le_div_of_nonneg_left hp.le
    (floor_positive W y) (floor_lower Q W y))) hp.le

omit [DecidableEq L] in
theorem signal_diff (h : MomentBound W C) :
    W.informativeness P-W.informativeness Q ≤
      Fintype.card L*C*∑ a, |P.weight a-Q.weight a| := by
  apply (sub_le_sub (W.signal_tangent P Q) (le_refl (W.informativeness Q))).trans
  unfold informativeness expect
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [← sub_mul,mul_comm _ (|_|)]
  exact mul_le_mul (le_abs_self _) (W.conditional_kl Q h a)
    (kl_nonneg (W.positive a) (W.output_pos Q)) (abs_nonneg _)

def signal : C(Msg L,ℝ) :=
  ⟨fun u => linearTest W.divergenceAt u-W.cost u,(linear_cont _).sub W.cost_cont⟩

omit [DecidableEq L] in
theorem signal_at (u : Msg L) : W.signal u = W.informativeness (state u) := by
  rw [← W.signal_decomp,state,W.coord_info]
  change (∑ a, W.divergenceAt a*u.val a) - W.cost u = _
  exact congrArg (fun x => x-W.cost u) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

omit [DecidableEq L] in
theorem signal_lip (h : MomentBound W C) (u v : Msg L) :
    |W.signal u-W.signal v| ≤ Fintype.card L*C*distance₁ u v := by
  rw [W.signal_at,W.signal_at]
  refine abs_sub_le_iff.mpr ⟨W.signal_diff _ _ h,?_⟩
  have he := W.signal_diff (state v) (state u) h
  simp only [state,abs_sub_comm (v.val _) (u.val _)] at he
  exact he

omit [DecidableEq L] in
theorem signal_cap : ‖W.signal‖ ≤ Fintype.card L := by
  apply (ContinuousMap.norm_le _ (Nat.cast_nonneg _)).mpr
  intro u
  rw [norm_eq_abs,W.signal_at,abs_of_nonneg (W.signal_range _).1]
  exact (W.signal_range _).2

end Side
end Visibility
