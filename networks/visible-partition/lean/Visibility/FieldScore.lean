module
public import Visibility.NoisyCurvature

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

open ReplicaMetric SBM Astra.Binary
variable {n : ℕ} [NeZero n] [DecidableEq L] (M : SBM L) (R : Side L Y) (H : Side L Z)
  {t b d r : ℝ}

theorem uniform_full (i : Fin n) : 0 < (uniform (Fin n)).weight i := by
  change 0 < (Fintype.card (Fin n):ℝ)⁻¹
  positivity

def site (n : ℕ) [NeZero n] := randomMark (uniform_full (n := n)) (labelsAt n) H

theorem site_info (Q : FiniteLaw (Labels n L)) : (site H n).info Q = H.average (emp Q) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [site,randomMark,mixture_info,expect_uniform,Fintype.card_fin]
  change (∑ i, (H.atLabel i).info Q) / n = _
  rw [H.sum_info,mul_div_cancel_left₀ _ hn.ne']

def experiment (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  (R.column n).append (M.network sm hu)

def withField (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  fieldPrice (M.iid n) (experiment M R sm hu) (site H n) n

def score (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  observed (M.iid n) (experiment M R sm hu) (site H n) n (site H n).info

def bending (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  curvature (M.iid n) (experiment M R sm hu) (site H n) n

omit [DecidableEq L] in
theorem withField_deriv (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (z : ℝ) :
    HasDerivAt (withField M R H sm hu) (score M R H sm hu z) z :=
  field_deriv _ _ _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) z

omit [DecidableEq L] in
theorem score_deriv (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) (z : ℝ) :
    HasDerivAt (score M R H sm hu) (bending M R H sm hu z) z :=
  second_deriv _ _ _ _ z

omit [DecidableEq L] in
theorem withField_zero (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    withField M R H sm hu 0 = graphCost M R t n := by
  rw [withField,field_zero,graph_cost_eq M R sm hu]
  rfl

theorem score_zero (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    score M R H sm hu 0 = H.average (averageLaw M R t n) := by
  rw [score,observed_zero]
  unfold Side.average averageLaw population
  rw [pooled_eval _ _ H.cost_cont]
  rw [show (site H n).info = fun Q => H.average (emp Q) from funext (site_info H)]
  rfl

end MarkFlow
end Visibility
