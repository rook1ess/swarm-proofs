module
public import Visibility.WalkCharge

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}


open Ordered
variable {d b : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν) (ho : Below d b μ ν)

include hm hn

theorem response_empty (w : Children L 0) (u a : Msg L) :
    response M μ ν u a w = probeGap M μ ν u := by
  have hf : Form (charge M w u u a - rowEntropy M u : C(Msg L,ℝ)) := by
    convert (Form.link M u).combo (constant_form 1) (1-log (M.link u a)) (-1) using 1
    funext v
    rw [ContinuousMap.sub_apply,charge_empty,log_div (M.link_pos _ _).ne' (M.link_pos _ _).ne']
    change _ - Λ (M.link u v) = _
    rw [Λ]
    ring
  have he := gap_form M hm hn _ hf
  rw [map_sub] at he
  exact sub_eq_zero.mp he

include hd hw ho

theorem charge_zero_start (w : Children L 0) {z : Msg L} (hz : z ∈ zeros M μ ν)
    (u a : Msg L) : gap ν μ (charge M w u z a) = 0 := by
  have hf : Form (charge M w u z a - timesLog M hd z u : C(Msg L,ℝ)) := by
    convert (Form.link M u).multiply (-log (M.link z a)) using 1
    funext v
    rw [ContinuousMap.sub_apply,charge_empty,log_div (M.link_pos _ _).ne' (M.link_pos _ _).ne',
      times_log_eval M hd (b := b) (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩)]
    ring
  have hg : readout μ (columnMean M z) = readout ν (columnMean M z) := by
    rw [row_readout,row_readout]
    exact (sub_eq_zero.mp hz).symm
  have he := gap_form M hm hn _ hf
  rw [map_sub,times_log_zero M hd ho (column_open M hw z) hg,sub_zero] at he
  exact he

theorem charge_zero (hc : ∀ ⦃a z⦄, a ∈ S → z ∈ zeros M μ ν → attach M a z ∈ zeros M μ ν)
    (hmem : ∀ i, w i ∈ S) {z : Msg L} (hz : z ∈ zeros M μ ν) (u a : Msg L) :
    gap ν μ (charge M w u z a) = 0 := by
  induction k generalizing z u with
  | zero => exact charge_zero_start M hd hw hm hn ho _ hz _ _
  | succ k ih =>
    rw [← prepend_drop w,charge_step,map_smul,
      ih (w := drop w) (fun i => hmem i.succ) (hc (hmem 0) hz),smul_zero]

end Walk
end Visibility
