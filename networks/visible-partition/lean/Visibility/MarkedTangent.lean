module
public import Visibility.MeanStarError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


open GraphKL
variable {s : ℝ}

def tangentCost (q n : ℕ) (d b t D : ℝ) :=
  t/n*edgeCost d b + ((2*b+1)^2/(2*n)+GraphKL.width d b*b/2*(q*√D))

def pairRead (t : ℝ) (n : ℕ) :=
  W.fullEval M (n := n) t (fun Q => edgeInfo (M.weights n) Q/(n:ℝ)^2)

theorem readout_bound (hd : 0 < d) (hb : 1 ≤ b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (s : ℝ) (n : ℕ) [NeZero n] :
    |W.pairRead M s n - W.fullEval M (n := n) s (fun Q => M.H (emp Q))| ≤
      (2*b+1)^2/(2*n)+GraphKL.width d b*b/2*(Fintype.card L*√(W.meanDependence M s n)) := by
  have he := (graph_abs M W s (fun Q => edgeInfo (M.weights n) Q/(n:ℝ)^2)
    (fun Q => M.H (emp Q))).trans (W.full_mono M s (edge_independent M hd hb hw))
  rw [W.full_add,W.full_const,W.full_mul] at he
  have hw' := GraphKL.width_pos hd (zero_lt_one.trans_le hb)
  have hp := zero_lt_one.trans_le hb
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_abs M W s n) (by positivity)))

omit [NeZero n] [DecidableEq L] in
theorem readout_repr (s : ℝ) (n : ℕ) :
    W.pairRead M s n =
      condition (W.column n).kernel (fun P => GraphKL.prediction P (M.weights n) (s/n)) (M.iid n) /
        (n:ℝ)^2 := by
  unfold pairRead fullEval
  simp only [prediction_condition,condition,expect_div,Model.channel_eq]

omit [DecidableEq L] in
theorem graph_secant (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : 0 < s) (hst : s < t) :
    (t-s)*n*(W.pairRead M s n-t/n*edgeCost d b) ≤
      W.graphPrice M t (M.iid n)-W.graphPrice M s (M.iid n) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let e := t/n*edgeCost d b
  let N := (Fintype.card (Edge n):ℝ)
  let L₀ := (W.column n).kernel
  let P := M.iid n
  let I := condition L₀ (fun Q => GraphKL.prediction Q (M.weights n) (s/n)) P
  have he : N*e/(n:ℝ)^2 ≤ e := by
    rw [div_le_iff₀ (by positivity),mul_comm e]
    exact mul_le_mul_of_nonneg_right (edge_count n) (mul_pos sm.pos (cost_pos hd sm.hpos)).le
  have h := (P.output L₀).expect_mono fun y => (GraphKL.sandwich (P.posterior L₀ y)
    hd sm (M.edge_box hw) (div_pos hs hn) (div_lt_div_of_pos_right hst hn)).1
  rw [expect_mul_left,expect_sub,expect_const,expect_sub,← sub_div] at h
  rw [graphPrice,graphPrice,add_sub_add_left_eq_sub,readout_repr]
  calc
    _ ≤ (t-s)*n*(I/(n:ℝ)^2 - N*e/(n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub le_rfl he) (mul_pos (sub_pos.mpr hst) hn).le
    _ = (t-s)/n*(I-N*e) := by field_simp
    _ ≤ _ := h

theorem marked_tangent (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : 0 < s) (hst : s < t) :
    (t-s)*n*(W.fullEval M (n := n) s (fun Q => M.H (emp Q)) -
      tangentCost (Fintype.card L) n d b t (W.meanDependence M s n)) ≤
        W.graphPrice M t (M.iid n)-W.graphPrice M s (M.iid n) := by
  apply le_trans _ (W.graph_secant M hd sm hw hs hst)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hst.le) (Nat.cast_nonneg _))
  unfold tangentCost
  linarith only [(abs_le.mp (W.readout_bound M hd sm.top hw s n)).1]

end Side
end Visibility
