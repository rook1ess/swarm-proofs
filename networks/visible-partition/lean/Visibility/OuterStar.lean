module
public import Visibility.DegreeRate
public import Visibility.CycleCovariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest Finset
variable {n : ℕ} {V U : Finset (Fin n)} {e : Edge n} {i j : Fin n}

def internal (V : Finset (Fin n)) :=
  univ.filter fun e : Edge n => e.val.1 ∈ V ∧ e.val.2 ∈ V

def outward (V : Finset (Fin n)) (i : Fin n) := DegreeTest.star i \ internal V

theorem internal_iff : e ∈ internal V ↔ e.val.1 ∈ V ∧ e.val.2 ∈ V := by
  simp [internal]

theorem internal_mono (h : U ⊆ V) : internal U ⊆ internal V := by
  intro e he
  exact internal_iff.mpr ⟨h (internal_iff.mp he).1,h (internal_iff.mp he).2⟩

theorem outward_mono (h : U ⊆ V) (i) : outward V i ⊆ outward U i :=
  sdiff_subset_sdiff Subset.rfl (internal_mono h)

theorem outward_star (V : Finset (Fin n)) (i) : outward V i ⊆ DegreeTest.star i :=
  sdiff_subset

theorem outward_iff : e ∈ outward V i ↔ touches i e ∧ e ∉ internal V := by
  simp [outward,DegreeTest.star]

theorem outward_disjoint (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j) :
    Disjoint (outward V i) (outward V j) := by
  apply disjoint_left.mpr
  intro e h h'
  apply (outward_iff.mp h).2
  rw [internal_iff]
  rcases (outward_iff.mp h).1 with he|he <;>
    rcases (outward_iff.mp h').1 with hf|hf
  · exact (hne (he.symm.trans hf)).elim
  · exact ⟨he.symm ▸ hi,hf.symm ▸ hj⟩
  · exact ⟨hf.symm ▸ hj,he.symm ▸ hi⟩
  exact (hne (he.symm.trans hf)).elim

def partner (i : Fin n) (e : Edge n) := if e.val.1 = i then e.val.2 else e.val.1

theorem partner_inj (i : Fin n) : Set.InjOn (partner i) (↑(DegreeTest.star i) : Set (Edge n)) := by
  rintro e he f hf h
  have h₁ := (mem_filter.mp he).2
  have h₂ := (mem_filter.mp hf).2
  unfold touches at h₁ h₂
  have h₃ := e.property
  have h₄ := f.property
  apply Subtype.ext
  apply Prod.ext <;> unfold partner at h <;> split_ifs at h <;> omega

theorem deleted_bound (V : Finset (Fin n)) (i : Fin n) :
    (DegreeTest.star i \ outward V i).card ≤ V.card := by
  let E := DegreeTest.star i \ outward V i
  have h₁ : E ⊆ DegreeTest.star i := sdiff_subset
  have h₂ : E.image (partner i) ⊆ V := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    have hv : e ∈ internal V := by
      by_contra hn
      exact (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨h₁ he,hn⟩)
    unfold partner
    split
    · exact (internal_iff.mp hv).2
    exact (internal_iff.mp hv).1
  have hi : Set.InjOn (partner i) (↑E : Set (Edge n)) :=
    (partner_inj i).mono (by exact h₁)
  exact (card_image_of_injOn hi).symm.trans_le (card_le_card h₂)

end Weighted
end Visibility
