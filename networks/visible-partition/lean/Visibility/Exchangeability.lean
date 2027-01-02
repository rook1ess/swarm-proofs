module
public import Visibility.PinPerm

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Reindex Pin Visibility.Star
variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n] (M : SBM L)

theorem graph_perm (t : ℝ) (m : ℕ) (π : Equiv.Perm (Fin n))
    {F G : Eval (Labels n L)}
    (hf : ∀ P Q, Aligned (labels L π) P Q → G Q = F P) :
    M.graphEval t m G = M.graphEval t m F := by
  have h : Aligned (labels L π) (M.iid n) (M.iid n) := M.iid_perm π
  have hk (x : Labels n L) : Aligned (graph π) (M.channel t x)
      (M.channel t (labels L π x)) := M.channel_perm π t x
  rw [graphEval,graphEval,sample,sample,condition,condition]
  apply (h.output hk).eval
  intro g
  exact congrArg (· / (m:ℝ))
    (Finset.sum_congr rfl fun k _ => steps_perm π hf k (h.posterior hk g))

theorem local_perm (t : ℝ) (m : ℕ) (F : C(Msg L × Law L,ℝ)) (i j : Fin n) :
    M.graphEval t m (localTest F i) = M.graphEval t m (localTest F j) := by
  apply M.graph_perm t m (Equiv.swap j i)
  intro P Q h
  have he := msg_perm _ h j
  rw [Equiv.swap_apply_left] at he
  rw [localTest,localTest,he,emp_perm _ h]

theorem local_average (t : ℝ) {m : ℕ} (hm : 0 < m) (F : C(Msg L × Law L,ℝ)) (i : Fin n) :
    M.graphEval t m (localTest F i) = M.graphEval (n := n) t m
      (fun Q => (uniform (Fin n)).expect fun j => F (vertex j Q,emp Q)) := by
  have h := (uniform (Fin n)).expect_const (M.graphEval t m (localTest F i))
  rw [← h]
  apply Eq.trans (expect_congr (g := fun j => M.graphEval t m (localTest F j)) _
    (M.local_perm t m F i))
  unfold graphEval
  simp only [expect,Pin.sample_sum _ _ _ _ _ hm,Pin.sample_mul]
  rfl

theorem exchange (t : ℝ) {m : ℕ} (hm : 0 < m) (i : Fin n)
    (f : C(Msg L,ℝ)) (G : Law L → ℝ) (hG : Continuous G) :
    M.graphEval t m (fun Q => f (vertex i Q) * G (emp Q)) =
      M.sampleEval t m n (fun μ => Visibility.Star.eval f μ * G μ) := by
  let F : C(Msg L × Law L,ℝ) :=
    ⟨fun z => f z.1 * G z.2,(f.continuous.comp continuous_fst).mul (hG.comp continuous_snd)⟩
  apply (M.local_average t hm F i).trans
  rw [sample_eval]
  have he (Q : FiniteLaw (Labels n L)) :
      (uniform (Fin n)).expect (fun j => F (vertex j Q,emp Q)) =
        Visibility.Star.eval f (emp Q) * G (emp Q) := by
    change (uniform (Fin n)).expect (fun j => f (vertex j Q) * G (emp Q)) =
      Visibility.Star.eval f (Visibility.Star.pool (fun j => vertex j Q)) * G (emp Q)
    rw [expect_mul_right,Visibility.Star.pool_eval]
  rw [funext he]
  rfl

end SBM
end Visibility
