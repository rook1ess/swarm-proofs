module
public import Visibility.QuadraticEntropy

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

def graphCost (t : ℝ) (n : ℕ) [NeZero n] := W.graphPrice M t (M.iid n)/n
def graphSlope (t : ℝ) (n : ℕ) [NeZero n] :=
  condition (W.column n).kernel (M.rawG t) (M.iid n)/(n:ℝ)^2

omit [DecidableEq L] in
theorem graph_cost_eq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    graphCost M W t n = ((W.column n).append (M.network sm hu)).info (M.iid n) / n := by
  rw [graphCost,W.graphPrice_eq M sm hu]

theorem graph_cost_deriv (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    HasDerivAt (fun s => graphCost M W s n) (graphSlope M W t n) t := by
  have he := W.density_deriv M sm hu 1
  have e (F : Eval (Labels n L)) : randomPins (uniform (Fin n)) (labelsAt n) 1 F = F := by
    funext Q
    simp [randomPins,steps]
  simpa [Side.density,Side.derivative,graphCost,graphSlope,sample,e] using he

omit [DecidableEq L] [NeZero n] in
theorem graph_jensen (t : ℝ) (F : Eval (Labels n L)) :
    W.fullEval M t F ^ 2 ≤ W.fullEval M t (fun Q => F Q ^ 2) :=
  (sq_expect_le_expect_sq _ _).trans (expect_mono _ fun _ => sq_expect_le_expect_sq _ _)

def absDependence (Q : FiniteLaw (Labels n L)) :=
  defect (uniform (Fin n)) (labelsAt n) Q

theorem mean_abs (t : ℝ) (n : ℕ) [NeZero n] :
    W.fullEval M (n := n) t absDependence ≤
    (Fintype.card L:ℝ) * √(W.meanDependence M t n) := by
  have he := (graph_jensen M W t (absDependence (L := L) (n := n))).trans
    (W.full_mono M t (fun Q => defect_sq (uniform (Fin n)) (labelsAt n) Q))
  rw [W.full_mul] at he
  have hd : 0 ≤ W.meanDependence M t n :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => dependence_nonneg _ _ _
  apply (le_abs_self _).trans
  rw [← Real.sqrt_sq_eq_abs]
  apply (sqrt_le_sqrt he).trans_eq
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)]
  rfl

omit [DecidableEq L] in
theorem raw_edge_estimate (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (P : FiniteLaw (Labels n L)) :
    |M.rawG t P/(n:ℝ)^2 - condition (M.channel t) (edgeInfo (M.weights n)) P/(n:ℝ)^2| ≤
       t/n*edgeCost d b := by
  have he := rate_error P hd sm (M.edge_box hw)
  rw [prediction_condition] at he
  rw [Model.channel_eq]
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2),div_le_iff₀ (by positivity)]
  exact he.trans ((mul_le_mul_of_nonneg_right (edge_count n)
    (mul_pos sm.pos (cost_pos hd sm.hpos)).le).trans_eq (mul_comm _ _))

omit [DecidableEq L] in
theorem slope_joint (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    |graphSlope M W t n - W.fullEval M (n := n) t (fun Q => edgeInfo (M.weights n) Q/(n:ℝ)^2)| ≤
       t/n*edgeCost d b := by
  rw [graphSlope,Side.fullEval,condition,condition,← expect_div,← expect_sub]
  apply abs_expect_le
  intro y
  rw [condition,expect_div]
  exact raw_edge_estimate M hd sm hw _

end ReplicaMetric
end Visibility
