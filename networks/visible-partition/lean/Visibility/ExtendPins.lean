module
public import Visibility.GraphChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Grow Pin
namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} (M : SBM L)

def oldLabels (n : ℕ) (i : Fin n) (x : Labels (n+1) L) := x i.succ

theorem extend_marginal (P : FiniteLaw (Labels n L)) (i : Fin n) :
    Pin.marginal (M.extend P) (oldLabels n i) = Pin.marginal P (labelsAt n i) := by
  apply weights_ext
  intro a
  rw [Pin.weight,Pin.weight,M.extend_eval]
  simp only [indic,oldLabels,cons_succ,expect_const]
  rfl

theorem extend_given (P : FiniteLaw (Labels n L)) (i : Fin n) (a : L) :
    given (M.extend P) (oldLabels n i) a = M.extend (given P (labelsAt n i) a) := by
  have he := M.extend_marginal P i
  apply weights_ext
  intro x
  unfold Pin.marginal at he
  simp only [given,posterior,he]
  simp only [extend,Pin.reveal,oldLabels,labelsAt]
  split
  · rfl
  · rw [mul_assoc,mul_div_assoc]
    rfl

variable [NeZero n]

theorem extend_steps (k : ℕ) (P : FiniteLaw (Labels n L)) (F : Eval (Labels (n+1) L)) :
    steps (uniform (Fin n)) (oldLabels n) k F (M.extend P) =
      steps (uniform (Fin n)) (labelsAt n) k (fun Q => F (M.extend Q)) P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Pin.succ,Pin.next,M.extend_marginal,M.extend_given,ih]

theorem extend_pins (m : ℕ) (P : FiniteLaw (Labels n L)) (F : Eval (Labels (n+1) L)) :
    randomPins (uniform (Fin n)) (oldLabels n) m F (M.extend P) =
      randomPins (uniform (Fin n)) (labelsAt n) m (fun Q => F (M.extend Q)) P := by
  simp only [randomPins,M.extend_steps]

open Astra.Binary
def pinCost (t : ℝ) (m n : ℕ) [NeZero n] :=
  randomPins (uniform (Fin n)) (labelsAt n) m (M.graphCost t) (M.iid n)

def skipRoot (t : ℝ) (m n : ℕ) [NeZero n] :=
  randomPins (uniform (Fin n)) (oldLabels n) m (M.graphCost t) (M.iid (n+1))

theorem skip_chain {t b : ℝ} (sm : Small (t/((n+1:ℕ):ℝ)) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (m : ℕ) :
    let s := oldDensity n t
    M.skipRoot t m n = M.pinCost s m n +
      sample (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel s) m (M.birthKL s) := by
  intro s
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [skipRoot,← M.extend_iid,M.extend_pins,sample,condition_pins,pinCost,← pins_add]
  exact congrArg (fun F => randomPins (uniform (Fin n)) (labelsAt n) m F (M.iid n))
    (funext fun P => M.graph_chain hn sm hu P)

end SBM
end Visibility
