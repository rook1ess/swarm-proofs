module
public import Visibility.DecisionGrow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Menu
open Pin Grow Astra.Binary
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) (M : SBM L) {t b B : ℝ} {n m : ℕ} [NeZero n]

def loss (B : ℝ) := 2*B + 2*(B + |D.utility 0|)

theorem grow_one (sm : Small (oldDensity n t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (hB : 0 ≤ B) (h : ∀ a i, |D.reward a i| ≤ B)
    (hm : 0 < m) :
    D.decision M (oldDensity n t) m n ≤ D.decision M t m (n+1) + D.loss B / n := by
  let p := uniform (Fin n)
  let V := SBM.labelsAt (L := L) n
  let F : Eval (Labels (n+1) L) := condition (M.channel t) D.value
  have hb (Q) : |F Q| ≤ B + |D.utility 0| := abs_expect_le _ fun _ => D.value_bound h _
  let W := SBM.labelsAt (L := L) (n+1)
  have hi : F ≤ condition (Pin.reveal (W 0)) F := by
    intro Q
    unfold F
    rw [condition_comm]
    exact expect_mono _ fun _ => D.refines _ _
  have hl := avoid_uniform W hb hi hm (M.iid (n+1))
  change randomPins p (SBM.oldLabels n) m F (M.iid (n+1)) -
      randomPins (uniform (Fin (n+1))) W m F (M.iid (n+1)) ≤ _ at hl
  have hs := pins_mono p V (M.iid n) m (F := condition (M.channel (oldDensity n t)) D.value)
    (G := fun P => F (M.extend P) + 2*B/(n+1)) (fun P => D.value_split M sm hu h P)
  rw [pins_add,pins_const _ _ _ _ hm,← M.extend_pins,M.extend_iid] at hs
  rw [decision_eq,decision_eq,SBM.graphEval,SBM.graphEval,sample,sample,condition_pins,condition_pins]
  apply hs.trans
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd : 2*B/((n:ℝ)+1) ≤ 2*B/n := div_le_div_of_nonneg_left (by positivity) hn (by linarith)
  rw [loss,add_div]
  unfold F W at *
  linarith

end Menu
end Visibility
