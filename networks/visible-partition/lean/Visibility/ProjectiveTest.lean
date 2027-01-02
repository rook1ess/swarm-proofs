module
public import Visibility.LinkGap

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}


def mass (u : Msg L) := ∑ a, M.field a u

theorem mass_form : Form (mass M) := Form.total (Form.field M)

theorem mass_pos (u : Msg L) : 0 < mass M u := by
  have : Nonempty L := M.inhabited
  exact Finset.sum_pos (fun _ _ => M.field_pos _ _) Finset.univ_nonempty

def along (z u : Msg L) (a : L) := M.field a u - mass M u/mass M z*M.field a z

def gapSize (z u : Msg L) := √(∑ a, along M z u a ^ 2)

theorem along_sum (z u : Msg L) : ∑ a, along M z u a = 0 := by
  unfold along
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  change mass M u-mass M u/mass M z*mass M z = 0
  rw [div_mul_cancel₀ _ (mass_pos M z).ne',sub_self]

theorem size_square (z u : Msg L) :
    gapSize M z u ^ 2 = ∑ a, along M z u a ^ 2 :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def perspective : C(Msg L,ℝ) :=
  ∑ i, quadratic (Form.field M i) (mass_form M) (mass_pos M)

def projRem (z u : Msg L) := gapSize M z u ^ 2/mass M u

theorem projective_expansion : Expansion (perspective M) (projRem M) := by
  have he : projRem M = fun z u => ∑ i, squareRem (M.field i) (mass M) z u := by
    funext z u
    rw [projRem,size_square,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [squareRem,along,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (mass M u)]
  rw [he]
  exact Expansion.sum Finset.univ fun i _ =>
    square_expansion (Form.field M i) (mass_form M) (mass_pos M)

theorem proj_nonneg (z u : Msg L) : 0 ≤ projRem M z u :=
  div_nonneg (sq_nonneg _) (mass_pos M _).le

theorem size_pos {z u : Msg L} (h : 0 < projRem M z u) : 0 < gapSize M z u := by
  have hh := (div_pos_iff_of_pos_right (mass_pos M u)).mp h
  exact lt_of_le_of_ne (sqrt_nonneg _) (by intro he;rw [← he] at hh;norm_num at hh)

def variation (μ ν : Law L) := gap ν μ (perspective M)

theorem variation_nonneg (h : Astra.Refines μ ν) : 0 ≤ variation M μ ν :=
  gap_positive h _ ((projective_expansion M).support (proj_nonneg M))

end Ordered
end Visibility
