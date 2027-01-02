module
public import Visibility.RelativeRemainder

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}


def probeGap (μ ν : Law L) : C(Msg L,ℝ) :=
  ⟨fun u => M.probe ν u-M.probe μ u,(M.probe_cont ν).sub (M.probe_cont μ)⟩

theorem probe_expansion (μ ν : Law L) :
    Expansion (probeGap M μ ν) (fun z u => gap ν μ (markRem M z u)) := by
  have h (z u) : gap ν μ (markRem M z u) =
      (M.probe ν u - M.probe ν z - linearTest (M.tangent ν z) u) -
      (M.probe μ u - M.probe μ z - linearTest (M.tangent μ z) u) := by
    rw [gap_eval]
    exact congrArg₂ (· - ·) (M.rem_eval ν z u) (M.rem_eval μ z u)
  constructor
  · intro z
    rw [h,M.tangent_zero,M.tangent_zero]
    ring
  · intro z
    let c := fun a => M.tangent ν z a-M.tangent μ z a
    refine ⟨fun a => 1*c a+(M.probe ν z-M.probe μ z),fun u => ?_⟩
    rw [linear_combo,h]
    unfold c
    rw [linear_diff]
    change M.probe ν u-M.probe μ u = _
    ring

theorem rem_nonnegative (h : Astra.Refines μ ν) (z u : Msg L) :
    0 ≤ gap ν μ (markRem M z u) :=
  gap_positive h _ (M.rem_supported z u)

theorem gap_eval_pair (μ ν : Law L) :
    gap ν μ (probeGap M μ ν) = pair (gap ν μ) (gap ν μ) (entropyPair M) := rfl

theorem pair_positive (h : Astra.Refines μ ν) :
    0 ≤ pair (gap ν μ) (gap ν μ) (entropyPair M) :=
  gap_positive h (probeGap M μ ν) (M.probe_diff_supported h)

end Ordered
end Visibility
