module
public import Visibility.StarDecoration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest
variable {n : ℕ} {U V : Finset (Fin n)} {w : ℕ → ℝ} {e : Edge n} {g : Graph n}

def bridges (U V : Finset (Fin n)) :=
  internal (U ∪ V) \ (internal U ∪ internal V)

theorem bridges_symm (U V : Finset (Fin n)) : bridges U V = bridges V U := by
  rw [bridges,bridges,Finset.union_comm U V,Finset.union_comm (internal U)]

theorem bridge_card (U V : Finset (Fin n)) :
    (bridges U V).card ≤ (U ∪ V).card^2 := by
  have h : (internal (U ∪ V)).image Subtype.val ⊆ (U ∪ V) ×ˢ (U ∪ V) := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr (internal_iff.mp he)
  have hh := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_product,← sq] at hh
  exact (Finset.card_le_card (Finset.sdiff_subset (s := internal (U ∪ V)))).trans hh

theorem bridge_deleted {i : Fin n} (hd : Disjoint U V) (hi : i ∈ U)
    (he : e ∈ outward U i \ outward (U ∪ V) i) : e ∈ bridges U V := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp he
  obtain ⟨ht,h₃⟩ := outward_iff.mp h₁
  apply Finset.mem_sdiff.mpr
  refine ⟨Classical.byContradiction fun hu => h₂ (outward_iff.mpr ⟨ht,hu⟩),?_⟩
  rw [Finset.mem_union,not_or]
  refine ⟨h₃,fun h => ?_⟩
  apply Finset.disjoint_left.mp hd hi
  rcases ht with h'|h'
  · exact h' ▸ (internal_iff.mp h).1
  exact h' ▸ (internal_iff.mp h).2

theorem bridge_tally {i : Fin n} (hd : Disjoint U V) (hi : i ∈ U)
    (hg : ∀ e ∈ bridges U V, g e = false) :
    tally (outward U i) g = tally (outward (U ∪ V) i) g := by
  unfold tally
  symm
  apply Finset.sum_subset (outward_mono Finset.subset_union_left _)
  intro e he he'
  rw [hg e (bridge_deleted hd hi (Finset.mem_sdiff.mpr ⟨he,he'⟩))]
  rfl

theorem bridge_free (hd : Disjoint U V) (hg : ∀ e ∈ bridges U V, g e = false) (w : ℕ → ℝ) :
    decoration w U g * decoration w V g = decoration w (U ∪ V) g := by
  rw [decoration,decoration,decoration,Finset.prod_union hd]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => congrArg w (bridge_tally hd hi hg)
  rw [bridges_symm] at hg
  rw [Finset.union_comm]
  exact Finset.prod_congr rfl fun i hi => congrArg w (bridge_tally hd.symm hi hg)

end Weighted
end Visibility
