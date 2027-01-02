module
public import Visibility.TrueTemplate
public import Visibility.QuadraticTable
public import Visibility.LossControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Net Holdout RecoveryFit Astra.Binary

namespace Net.Experiment
variable (E : Experiment) {m : ℕ} [NeZero m]

def sampleCost (b : ℝ) :=
  (2+2*E.u^2*b^2) + (2*Real.sqrt (((E.w+2:ℕ):ℝ)*b)+(3*b+4*E.u^2*b^3))

def measureTable (g : Graph (E.front m)) (v : Fans (E.front m) m) (r : Graph m) :=
  fromGraph (E.size m) (E.anchor m g) v r

def blockData (m : ℕ) [NeZero m] (g : Graph (E.size m)) :=
  let v := views (E.front m) m g
  E.measureTable v.1 v.2.1 v.2.2

def blockEstimate (m : ℕ) [NeZero m] (g : Graph (E.size m)) :=
  inferParams E.claim (E.blockData m g) m

end Net.Experiment

namespace SBM
variable {q m : ℕ} [NeZero m] (M : SBM (Fin q)) (E : Experiment)
    (π : Grouping (Fin q) (Fin E.claim)) {b : ℝ}

theorem data_error (sm : Small (E.u/E.front m) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (z : Sample (E.front m) (Fin q)) :
    (M.freshGraph m E.u z.1).expect (fun y =>
      loss (M.planted E π z).tables (E.measureTable z.2 (leaves y.1) y.2) m) ≤
    E.sampleCost b / Real.sqrt m := by
  have hb := sm.hpos
  have hm : m ≤ E.front m := Nat.le_add_left _ _
  have hp : 0 < ((E.w+2:ℕ):ℝ) := by positivity
  have hn : (E.size m:ℝ) = ((E.w+2:ℕ):ℝ)*m := by rw [E.size_eq,Nat.cast_mul]
  have hr := E.test_rate m (Nat.pos_of_ne_zero (NeZero.ne m))
  apply loss_mean
  · unfold Experiment.sampleCost; positivity
  · intro D l hl
    apply (M.single_deviation (E.size m) sm hu hm (E.anchor m z.2) z.1 hl).trans
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  · intro D l hl j hj
    apply (M.pair_deviation hp hn hr E.u_pos sm hu hm (E.anchor m z.2) z.1 hl hj).trans
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)

def initialData (z : Sample (E.size m) (Fin q)) :=
  (observeSample (k := E.front m) (m := m) z).1

def sampleLoss (z : Sample (E.size m) (Fin q)) :=
  loss (M.planted E π (initialData E z)).tables (E.blockData m z.2) m

theorem sample_error (sm : Small (E.u/E.front m) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    (M.joint (E.size m) 1).expect (M.sampleLoss E π) ≤ E.sampleCost b / Real.sqrt m := by
  let F := fun (z : Sample (E.front m) (Fin q)) (y : Batch (Fin q) (E.front m) m × Graph m) =>
    loss (M.planted E π z).tables (E.measureTable z.2 (leaves y.1) y.2) m
  have hr : 1/(↑(E.front m + m:ℕ):ℝ) = E.u/E.front m :=
    E.test_rate _ (Nat.pos_of_ne_zero (NeZero.ne m))
  apply (M.train_fringe hr F).le.trans
  exact ((M.joint (E.front m) E.u).expect_mono (M.data_error E π sm hu)).trans_eq
    (expect_const _ _)

end SBM
end Visibility
