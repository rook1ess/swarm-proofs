module
public import Visibility.MeanPosterior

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

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)

open Visibility.Star
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {m : X → Law L}


variable [Nonempty L]

def markConstant (H : Side L Z) (d r : ℝ) :=
  ∑ y, (floorWeight H y)⁻¹/d*r^2

theorem mark_constant (hd : 0 < d) : 0 ≤ markConstant H d r :=
  Finset.sum_nonneg (fun y _ =>
    mul_nonneg (div_nonneg (inv_nonneg.mpr (floor_positive H y).le) hd.le) (sq_nonneg _))

include hb hr in
theorem mark_lip (h : Astra.Refines μ ν) :
    |H.average ν - H.average μ| ≤ markConstant H d r*radius (gap ν μ) hd b r := by
  change |gap ν μ (costTest H)| ≤ _
  rw [cost_outputs,map_sum,markConstant,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  apply (output_comparison H y (gap_positive h)).trans
  exact (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (output_square_bound H hd hb hr y (gap ν μ)))
    (inv_nonneg.mpr (floor_positive H y).le)).trans_eq (by ring)

def orderedAt (s z : ℝ) (μ ν : Law L) :=
  (s ≤ z ∧ Astra.Refines μ ν) ∨ (z ≤ s ∧ Astra.Refines ν μ)

def quadraticGap (μ ν : Law L) := 2*(M.H μ + M.H ν - M.coupling μ ν)

omit [Nonempty L] in
theorem quadratic_gap_eq (μ ν : Law L) :
    quadraticGap M μ ν = pair (gap ν μ) (gap ν μ) (entropyPair M) := by
  rw [pair_self,M.coupling_comm ν μ,quadraticGap,add_comm (M.H μ)]

omit [Nonempty L] in
theorem quadratic_gap_comm (μ ν : Law L) :
    quadraticGap M μ ν = quadraticGap M ν μ := by
  rw [quadraticGap,quadraticGap,M.coupling_comm μ ν,add_comm (M.H μ)]

omit [Nonempty L] in
theorem quadratic_gap_nonneg (h : orderedAt s z μ ν) : 0 ≤ quadraticGap M μ ν := by
  rcases h with h|h
  · rw [quadratic_gap_eq]
    exact pair_positive M h.2
  · rw [quadratic_gap_comm,quadratic_gap_eq]
    exact pair_positive M h.2

include hb hr in
theorem mark_lip_order (h : orderedAt s z μ ν) :
    |H.average ν-H.average μ| ≤ markConstant H d r * radius (gap ν μ) hd b r := by
  rcases h with h | h
  · exact mark_lip H hd hb hr h.2
  rw [abs_sub_comm,radius_symm hd hb.le hr.le]
  exact mark_lip H hd hb hr h.2

end Ordered
end Visibility
