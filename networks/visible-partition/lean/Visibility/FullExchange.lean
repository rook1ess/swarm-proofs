module
public import Visibility.FullBurden

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

open Reindex

omit [Fintype L] [DecidableEq L] [NeZero n] in
theorem column_perm (e : Equiv.Perm (Fin n)) (x : Labels n L) :
    Aligned (labels Y e) ((W.column n).kernel x)
      ((W.column n).kernel (labels L e x)) := by
  intro z
  change (∏ i, (W.kernel (labels L e x i)).weight (labels Y e z i)) =
    ∏ i, (W.kernel (x i)).weight (z i)
  rw [← Equiv.prod_comp e (fun i => (W.kernel (labels L e x i)).weight (labels Y e z i))]
  simp only [labels_apply]

omit [DecidableEq L] [NeZero n] in
theorem full_perm (t : ℝ) (e : Equiv.Perm (Fin n)) {F G : Eval (Labels n L)}
    (hf : ∀ P Q, Aligned (labels L e) P Q → G Q = F P) :
    W.fullEval M t G = W.fullEval M t F := by
  have h : Aligned (labels L e) (M.iid n) (M.iid n) := M.iid_perm e
  have hk (x : Labels n L) : Aligned (graph e) (M.channel t x)
      (M.channel t (labels L e x)) := M.channel_perm e t x
  unfold fullEval condition
  apply (h.output (W.column_perm e)).eval
  intro z
  have hp := h.posterior (W.column_perm e) z
  apply (hp.output hk).eval
  exact fun g => hf _ _ (hp.posterior hk g)

theorem full_mean (t : ℝ) (F : Msg L → Law L → ℝ) (i : Fin n) :
    W.fullEval M t (fun Q => F (SBM.vertex i Q) (emp Q)) =
    W.fullEval M (n := n) t
      (fun Q => (uniform (Fin n)).expect fun j => F (SBM.vertex j Q) (emp Q)) := by
  have h (j : Fin n) :
      W.fullEval M t (fun Q => F (SBM.vertex i Q) (emp Q)) =
      W.fullEval M t (fun Q => F (SBM.vertex j Q) (emp Q)) := by
    apply W.full_perm M t (Equiv.swap j i)
    intro P Q hh
    have he := msg_perm _ hh j
    rw [Equiv.swap_apply_left] at he
    rw [he,emp_perm _ hh]
  rw [← (uniform (Fin n)).expect_const (W.fullEval M t (fun Q => F (SBM.vertex i Q) (emp Q)))]
  apply Eq.trans (expect_congr (g := fun j => W.fullEval M t
    (fun Q => F (SBM.vertex j Q) (emp Q))) _ h)
  unfold fullEval condition
  rw [swap_expect]
  exact expect_congr _ fun _ => swap_expect _ _ _

end Side
end Visibility
