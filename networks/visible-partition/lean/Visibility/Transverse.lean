module
public import Visibility.ProjectiveTest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}


def directions (L : Type*) [Fintype L] : Set (L → ℝ) :=
  {h | ∑ i, h i = 0} ∩ {h | ∑ i, (h i)^2 = 1}

abbrev Direction (L : Type*) [Fintype L] := ↥(directions L)

instance compactDirection (L : Type*) [Fintype L] : CompactSpace (Direction L) := by
  apply isCompact_iff_compactSpace.mp
  have he := isCompact_univ_pi (fun _ : L => isCompact_Icc (a := (-1:ℝ)) (b := 1))
  apply he.of_isClosed_subset
  · exact (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).inter (isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const)
  · intro f hf i _
    have hh := (Finset.single_le_sum (f := fun j => (f j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hf.2
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hh)

def direction {z u : Msg L} (hp : 0 < projRem M z u) : Direction L := by
  have hv := size_pos M hp
  refine ⟨fun a => along M z u a/gapSize M z u,?_,?_⟩
  · simp only [Set.mem_ofPred_eq,← Finset.sum_div,along_sum,zero_div]
  · simp only [Set.mem_ofPred_eq,div_pow,← Finset.sum_div,← size_square,div_self (sq_pos_of_pos hv).ne']

theorem along_normalized {z u : Msg L} (hp : 0 < projRem M z u) (a : L) :
    M.field a u = mass M u/mass M z*M.field a z + gapSize M z u*(direction M hp).val a := by
  change _ = _ + gapSize M z u * (along M z u a/gapSize M z u)
  rw [mul_div_cancel₀ _ (size_pos M hp).ne',along,add_sub_cancel]

theorem not_proportional (z : Msg L) (h : Direction L) (c : ℝ) :
    ¬ ∀ a, h.val a = c*M.field a z := by
  intro he
  have hh : ∑ i, h.val i = 0 := h.property.1
  simp_rw [he,← Finset.mul_sum] at hh
  have hz : c = 0 := (mul_eq_zero.mp hh).resolve_right (mass_pos M z).ne'
  have h₂ : ∑ i, (h.val i)^2 = 1 := h.property.2
  simp [he,hz] at h₂

end Ordered
end Visibility
