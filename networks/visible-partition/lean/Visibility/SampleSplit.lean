module
public import Visibility.ObserveGraph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {I X Y L : Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype L] [DecidableEq L]
    (p : FiniteLaw I) (V : I → X → L) (P : FiniteLaw X) (K : X → FiniteLaw Y)

theorem avoid_bound {n : ℕ} [NeZero n] (W : Fin (n+1) → X → L) {B : ℝ}
    {F : Eval X} (hB : 0 ≤ B) (hF : ∀ Q, |F Q| ≤ B) {m : ℕ} (hm : 0 < m) :
    |randomPins (uniform (Fin (n+1))) W m F P -
      randomPins (uniform (Fin n)) (fun i => W i.succ) m F P| ≤ m*(2*B)/(n+1) := by
  apply avoid_pins W _ (by positivity) hm
  intro Q
  apply (abs_sub _ _).trans
  rw [two_mul]
  exact add_le_add (abs_expect_le _ fun _ => hF _) (abs_expect_le _ fun _ =>
    abs_expect_le _ fun _ => hF _)

theorem sample_sub (m : ℕ) (F G : Eval X) :
    sample p V P K m (fun Q => F Q - G Q) = sample p V P K m F - sample p V P K m G := by
  simp only [sample,condition,pins_sub,expect_sub]

theorem sample_le {m : ℕ} (hm : 0 < m) (F : Eval X) {B : ℝ} (h : ∀ Q, F Q ≤ B) :
    sample p V P K m F ≤ B :=
  (sample_mono p V P K m (G := fun _ => B) h).trans_eq (sample_const _ _ _ _ hm B)

end Pin

namespace SBM
open Pin Grow Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t b B : ℝ} {n m : ℕ} [NeZero n]

def graphEval (t : ℝ) (m : ℕ) (F : Eval (Labels n L)) :=
  sample (uniform (Fin n)) (labelsAt n) (M.iid n) (M.channel t) m F

theorem graph_split (sm : Small (oldDensity n t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (hm : 0 < m)
    {F : Eval (Labels (n+1) L)} (hB : 0 ≤ B) (hF : ∀ Q, |F Q| ≤ B) :
    let s := oldDensity n t
    |M.graphEval t m F - M.graphEval s m (M.inspectTest s F)| ≤ m*(2*B)/(n+1) := by
  intro s
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hh := avoid_bound (M.iid (n+1)) (labelsAt (n+1)) (F := condition (M.channel t) F)
    hB (fun Q => abs_expect_le _ fun _ => hF _) hm
  rw [graphEval,graphEval,sample,sample,condition_pins,condition_pins]
  have he : randomPins (uniform (Fin n)) (oldLabels n) m
      (condition (M.channel t) F) (M.iid (n+1)) =
      randomPins (uniform (Fin n)) (labelsAt n) m
        (condition (M.channel s) (M.inspectTest s F)) (M.iid n) := by
    rw [← M.extend_iid,M.extend_pins]
    exact congrArg (fun G => randomPins (uniform (Fin n)) (labelsAt n) m G (M.iid n))
      (funext fun Q => M.condition_split hn sm hu Q F)
  rw [← he]
  exact hh

end SBM
end Visibility
