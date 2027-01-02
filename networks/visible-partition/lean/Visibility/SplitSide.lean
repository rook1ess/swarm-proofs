module
public import Visibility.MeanBurden

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def tailColumn (n : ℕ) := tensor (fun i : Fin n => W.atLabel i.succ)

def fullEval (t : ℝ) (F : Eval (Labels n L)) :=
  condition (W.column n).kernel (condition (M.channel t) F) (M.iid n)

omit [DecidableEq L] [NeZero n] in
theorem tail_output (Q : FiniteLaw (Labels n L)) :
    (M.extend Q).output (W.tailColumn n).kernel = Q.output (W.column n).kernel := by
  apply weights_ext
  intro z
  change (M.extend Q).expect (fun x => ((W.tailColumn n).kernel x).weight z) = _
  rw [M.extend_eval]
  have h (a : L) (x : Labels n L) :
      ((W.tailColumn n).kernel (Grow.cons a x)).weight z = ((W.column n).kernel x).weight z := by
    change (∏ i : Fin n, (W.kernel (Grow.cons a x i.succ)).weight (z i)) = _
    simp only [Grow.cons_succ]
    rfl
  simp only [h,expect_const]
  rfl

omit [DecidableEq L] [NeZero n] in
theorem tail_posterior (Q : FiniteLaw (Labels n L)) (z : Fin n → Y) :
    (M.extend Q).posterior (W.tailColumn n).kernel z =
      M.extend (Q.posterior (W.column n).kernel z) := by
  apply weights_ext
  intro w
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.consEquiv (n := n) (fun _ => L)).surjective w
  apply mul_left_cancel₀ ((W.tailColumn n).output_pos (M.extend Q) z).ne'
  rw [FiniteLaw.bayes,W.tail_output]
  change (M.extend Q).weight (Grow.cons a x) * ((W.tailColumn n).kernel (Grow.cons a x)).weight z =
    _ * (M.extend (Q.posterior (W.column n).kernel z)).weight (Grow.cons a x)
  rw [M.extend_cons,M.extend_cons,mul_left_comm _ (M.prior.weight a),FiniteLaw.bayes]
  change M.prior.weight a * Q.weight x *
    (∏ i : Fin n, (W.kernel (Grow.cons a x i.succ)).weight (z i)) = _
  simp only [Grow.cons_succ,mul_assoc]
  rfl

omit [DecidableEq L] [NeZero n] in
theorem tail_condition (Q : FiniteLaw (Labels n L)) (F : Eval (Labels (n+1) L)) :
    condition (W.column (n+1)).kernel F (M.extend Q) =
    condition (W.column n).kernel
      (fun R => condition (W.atLabel 0).kernel F (M.extend R)) Q := by
  have h : ((W.atLabel 0).append (W.tailColumn n)).Iso (W.column (n+1)) :=
    split_tensor (fun i : Fin (n+1) => W.atLabel i)
  rw [← h.condition_eq,append_condition,condition_comm,condition,condition,W.tail_output]
  simp only [W.tail_posterior]

omit [DecidableEq L] in
theorem full_split (sm : Small (oldDensity n t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (F : Eval (Labels (n+1) L)) :
    W.fullEval M t F = W.fullEval M (oldDensity n t) (W.receive M (oldDensity n t) F) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold fullEval
  rw [← M.extend_iid,W.tail_condition]
  apply expect_congr
  intro y
  dsimp only
  rw [condition_comm]
  exact M.condition_split hn sm hu _ _

omit [DecidableEq L] [NeZero n] in
theorem full_append (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (F : Eval (Labels n L)) :
    W.fullEval M t F = condition ((W.column n).append (M.network sm hu)).kernel F (M.iid n) :=
  (append_condition (W.column n) (M.network sm hu) (M.iid n) F).symm

end Side
end Visibility
