module
public import Visibility.UnpinnedSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open GraphKL

omit [DecidableEq L] [NeZero n] in
theorem graph_abs (t : ℝ) (F G : Eval (Labels n L)) :
    |W.fullEval M t F-W.fullEval M t G| ≤ W.fullEval M t (fun P => |F P-G P|) := by
  unfold Side.fullEval condition
  simp only [← expect_sub]
  exact (abs_expect_sum _ _).trans (expect_mono _ fun _ => abs_expect_sum _ _)

theorem edge_independent (hd : 0 < d) (hb : 1 ≤ b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (Q : FiniteLaw (Labels n L)) :
    |edgeInfo (M.weights n) Q/(n:ℝ)^2 - M.H (emp Q)| ≤
       (2*b+1)^2/(2*n)+GraphKL.width d b*b/2*absDependence Q :=
  (abs_sub_le _ (infoPairs (uniform (Fin n)) (labelsAt n) Q M) _).trans
    (add_le_add (M.remove_diagonal Q hd hb hw)
      (empirical_error (uniform (Fin n)) (labelsAt n) Q M hd hb hw))

theorem entropy_slope (hd : 0 < d) (hb : 1 ≤ b) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    |graphSlope M W t n - W.fullEval M (n := n) t (fun Q => M.H (emp Q))| ≤
      t/n*edgeCost d b + ((2*b+1)^2/(2*n)+GraphKL.width d b*b/2*
         ((Fintype.card L:ℝ)*√(W.meanDependence M t n))) := by
  have he := (graph_abs M W t (fun Q => edgeInfo (M.weights n) Q/(n:ℝ)^2)
    (fun Q => M.H (emp Q))).trans (W.full_mono M t (edge_independent M hd hb hw))
  rw [W.full_add,W.full_const,W.full_mul] at he
  have hw' := GraphKL.width_pos hd sm.hpos
  have hp := sm.hpos
  exact (abs_sub_le _ _ _).trans (add_le_add (slope_joint M W hd sm hw)
    (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_abs M W t n) (by positivity)))))

theorem graph_entropy_gap (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : tailRate d b r < 1) :
    |W.fullEval M (n := n) t (fun Q => M.H (emp Q))-M.H (averageLaw M W t n)| ≤
       pairCost d b r/2 * graphDispersion M W t n hd b r := by
  have hu (a i) := (hw a i).2
  rw [graphDispersion,W.full_append M sm hu,W.full_append M sm hu]
  exact average_entropy M hd hb hr ((M.iid n).output (markedData M W t))
    (history M (markedData M W t)) hw hs

end ReplicaMetric
end Visibility
