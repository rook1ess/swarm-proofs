module
public import Visibility.PeakIdentity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {w v : Msg L} {S : Set (Msg L)} {g : L → ℝ}

variable {E : Dual L} {a : L → ℝ}


variable {d b : ℝ}

theorem weighted_log (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (i : L) (v : Msg L) :
    weightedGap μ ν i (logLink M v) = gap ν μ (gradient hd (columnMean M v) i) := by
  have he : logarithm hd (columnMean M v) = logLink M v := by
    ext u
    have hh := (half_le_self hd.le).trans (range_mean (column_open M hw v).close u).1
    change log (max _ _) = log (M.link v u)
    rw [max_eq_right hh,column_link]
  rw [gradient,he]
  rfl

theorem log_of_probe (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (ho : Below d b μ ν) (hz : probeGap M μ ν v = 0) (i : L) :
    weightedGap μ ν i (logLink M v) = 0 := by
  rw [weighted_log M hd hw]
  apply gradient_zero hd ho (column_open M hw v)
  rw [row_readout,row_readout]
  exact (sub_eq_zero.mp hz).symm

theorem probe_of_log (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (hz : ∀ i, weightedGap μ ν i (logLink M v) = 0) : probeGap M μ ν v = 0 := by
  have he : rowEntropy M v = timesLog M hd v v - affineCorrection M v v 1 := by
    ext u
    rw [ContinuousMap.sub_apply,times_log_eval M hd
      (b := b) (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩)]
    change Λ (M.link v u) = _ - (M.link v u - 1 + 1*log 1*M.link v u)
    rw [Λ,log_one]
    ring
  change gap ν μ (rowEntropy M v) = 0
  rw [he,map_sub,gap_form M hm hn _ (correction_form M _ _ _),sub_zero]
  simp only [timesLog,map_sum,map_smul,← weighted_log M hd hw,hz,smul_zero,
    Finset.sum_const_zero]

end Leaf
end Visibility
