module
public import Visibility.NoiseGain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}


def blend (z : Msg L) : C(Msg L,ℝ) :=
  ∑ i, noisy.weight i z • markRem M z (noisy.posterior i z)

def blendRem (z u v : Msg L) :=
  ∑ i, noisy.weight i z * excessCost (M.link (noisy.posterior i z) v)
    (M.link z v) (M.link (noisy.posterior i z) u/M.link z u)

theorem blend_expansion (z : Msg L) : Expansion (blend M z) (blendRem M z) :=
  Expansion.sum Finset.univ fun i _ => (mark_expansion M z (noisy.posterior i z)).scale _

theorem blend_nonneg (z u v : Msg L) : 0 ≤ blendRem M z u v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (noisy.weight_pos i z).le
    (excess_nonnegative (M.link_pos _ _) (M.link_pos _ _)
      (div_pos (M.link_pos _ _) (M.link_pos _ _)))

theorem blend_supported (z : Msg L) : Supported (blend M z) :=
  (blend_expansion M z).support (blend_nonneg M z)

theorem blend_eval (z : Msg L) (μ ν : Law L) :
    gap ν μ (blend M z) = gain noisy z (probeGap M μ ν) := by
  rw [blend,map_sum,gain_expansion _ _ (probe_expansion M μ ν)]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul]

theorem blend_strict (h : Rich M) (hz : Interior z) (hu : Interior u) :
    0 < gain noisy u (blend M z) := by
  apply lt_of_le_of_ne (gain_nonnegative _ _ (blend_supported M z))
  intro he
  have hh := gain_zero noisy u (blend_expansion M z) (blend_nonneg M z) he.symm
  apply noise_rank M h hz
  intro i
  apply rigid_gain M hu
  rw [gain_expansion _ _ (mark_expansion M _ _)]
  apply Finset.sum_eq_zero
  intro j _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun k _ => mul_nonneg (noisy.weight_pos k z).le
      (excess_nonnegative (M.link_pos (noisy.posterior k z) (noisy.posterior j u))
        (M.link_pos z _) (div_pos (M.link_pos (noisy.posterior k z) u) (M.link_pos z u))))).mp
          (hh j) i (Finset.mem_univ _)
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hi).resolve_left (noisy.weight_pos i z).ne')

end Ordered
end Visibility
