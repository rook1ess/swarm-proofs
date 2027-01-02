module
public import Visibility.ShiftDirections
public import Mathlib.Analysis.Convex.Integral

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


def weighted (u : Msg L) (i : L) : L → ℝ := u.val i • logField M u

theorem weighted_int (i : L) (μ : Law L) :
    Integrable (fun u => weighted M u i) μ.toMeasure :=
  ((coord_cont i).smul (logField_cont M)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def weightedMean (μ : Law L) (i : L) :=
  ∫ u, weighted M u i ∂μ.toMeasure

theorem weightedMean_eval (μ : Law L) (i j : L) :
    weightedMean M μ i j = ∫ u, u.val i * logField M u j ∂μ.toMeasure :=
  ((ContinuousLinearMap.proj j : (L → ℝ) →L[ℝ] ℝ).integral_comp_comm
    (weighted_int M i μ)).symm

theorem weightedMean_mem (h₁ : E 1 = 0)
    (hc : ∀ ⦃u v⦄, u ∈ S → v ∈ S → attach M u v ∈ S)
    (hμ : μ.toMeasure.support ⊆ S) (i : L) :
    weightedMean M μ i ∈ directions M S E := by
  let A := directions M S E
  apply A.convex.integral_mem A.isClosed_of_finiteDimensional _ (weighted_int M i μ)
  filter_upwards [Measure.support_mem_ae] with u hu
  exact A.smul_mem _ (field_direction M h₁ hc (hμ hu))

def weightedGap (μ ν : Law L) (i : L) :=
  (gap ν μ).comp (ContinuousLinearMap.mul ℝ _ (position i))

theorem weightedGap_eval (μ ν : Law L) (i : L) (f : C(Msg L,ℝ)) :
    weightedGap μ ν i f =
      (∫ u, u.val i * f u ∂ν.toMeasure) - ∫ u, u.val i * f u ∂μ.toMeasure := rfl

theorem weightedGap_one (hμ : M.HasPrior μ) (hν : M.HasPrior ν) (i : L) :
    weightedGap μ ν i 1 = 0 := by
  rw [weightedGap_eval]
  simp only [ContinuousMap.one_apply,mul_one,hμ i,hν i,sub_self]

end Leaf
end Visibility
