module
public import Visibility.ColumnDrift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [DecidableEq L] [NeZero n] [Nonempty L] (H : Side L Y) (R : Side L Z)
  {a p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)

theorem column_budget (ha : 0 < a) (hB : 1 ≤ B) (h : Band (boost H) a B)
    (hr : MomentBound R C) (hc : 0 ≤ C) :
    Budget (R.column n) (gate (site (boost H) n) hp)
      (driftFactor C a B (Fintype.card L)*rankCost L/p*n) := by
  refine ⟨pointBudget L n C,fun k => column_control R _ hr hc,fun S => ?_⟩
  have hk : 0 ≤ driftFactor C a B (Fintype.card L) := by
    unfold driftFactor historyFactor retention;positivity
  have he := (point_drift S (boost H) ha hB h hc).trans
    (mul_le_mul_of_nonneg_left (boost_rank S H) (mul_nonneg hk (Nat.cast_nonneg _)))
  rw [gate_excess,gate_gain]
  apply (mul_le_mul_of_nonneg_left he hp.1.le).trans_eq
  have := hp.1
  field_simp

def baseData (M : SBM L) (R : Side L Z) (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b) :=
  (M.network sm hu).append (R.column n)

def baseConstant (L : Type*) [Fintype L] (T d b C a B : ℝ) :=
  (networkCost T d b a B (Fintype.card L)+driftFactor C a B (Fintype.card L))*rankCost L

include hd in
theorem base_budget {T : ℝ} (ht : t ≤ T) (hT : 0 < T) (ha : 0 < a)
    (hB : 2*b ≤ B) (h : Band (boost H) a B) (hr : MomentBound R C) (hc : 0 ≤ C) :
    Budget (baseData M R sm (fun i j => (hw i j).2)) (gate (site (boost H) n) hp)
      (baseConstant L T d b C a B/p*n) := by
  have hg := gated_graph M hd sm hw hp H ht hT ha hB h
  have hs := column_budget (n := n) H R hp ha (by linarith [sm.top] : 1 ≤ B) h hr hc
  unfold baseConstant baseData
  rw [add_mul,add_div,add_mul]
  exact Budget.append _ hg hs

include hd in
omit [DecidableEq L] [NeZero n] [Nonempty L] in
theorem base_gram {T : ℝ} (ht : t ≤ T) (hr : MomentBound R C) (hc : 0 ≤ C) :
    GramBound (baseData M R sm (fun i j => (hw i j).2))
      (2*graphMoment T d b+graphMoment T d b*C) := by
  have he : graphMoment t d b ≤ graphMoment T d b := by unfold graphMoment;gcongr
  intro x y u
  apply (graph_extended M hd sm hw (column_edits R hr n) hc x y u).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  gcongr

end MarkFlow
end Visibility
