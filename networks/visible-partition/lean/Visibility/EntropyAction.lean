module
public import Visibility.EntropyInsertion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}

variable {d b : ℝ} {D : Law L} {h : L → ℝ}


variable {c e : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hc : 0 < c) (hh : Box c e h)

include hw in
theorem entropy_action (w : Msg L) :
    let a := linearTest h w
    let u := tilted hc hh w
    (childAction M (entropyTest hc h)).curry w =
      (a • rowEntropy M u + affineCorrection M w u a) - a • timesLog M hd w u := by
  intro a u
  ext v
  rw [ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,times_log_eval M hd
      (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩) w u v (b := b)]
  change M.link w v * entropyTest hc h (attach M w v) = _
  rw [entropyTest_eval hc hh]
  exact entropy_insert_formula (M.link_pos w v) (hc.trans_le (range_mean hh w).1)
    (M.link_pos u v) (join_mass M hc hh (attach_join M w v))

include hd hw hc hh in
theorem entropy_diff (hm : M.HasPrior μ) (hn : M.HasPrior ν) (ho : Below d b μ ν)
    {w : Msg L} (hz : readout μ (columnMean M w) = readout ν (columnMean M w)) :
    childDiff M μ ν (entropyTest hc h) w =
      linearTest h w * probeGap M μ ν (tilted hc hh w) := by
  change gap ν μ ((childAction M (entropyTest hc h)).curry w) = _
  rw [entropy_action M hd hw hc hh,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    gap_form M hm hn _ (correction_form M _ _ _),times_log_zero M hd ho (column_open M hw w) hz]
  rw [mul_zero,add_zero,sub_zero]
  rfl

include hd hw hc hh in
theorem entropy_diff_positive (hm : M.HasPrior μ) (hn : M.HasPrior ν) (ho : Below d b μ ν)
    {w : Msg L} (hz : readout μ (columnMean M w) = readout ν (columnMean M w)) :
    0 ≤ childDiff M μ ν (entropyTest hc h) w := by
  rw [entropy_diff M hd hw hc hh hm hn ho hz]
  exact mul_nonneg (hc.trans_le (range_mean hh w).1).le (probe_order M
    (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩) ho _)

end Leaf
end Visibility
