module
public import Visibility.StarDecoration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles Finset
variable {n k l : ℕ}

def term (w : ℕ → ℝ) (x : Loop k n) := adorned w (edges x) (verts x)
def loops (w : ℕ → ℝ) (k : ℕ) (g : Graph n) := ∑ x : Loop k n, term w x g

theorem inside (x : Loop k n) : edges x ⊆ internal (verts x) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  rw [internal_iff]
  change min (x i) (x (i+1)) ∈ verts x ∧ max (x i) (x (i+1)) ∈ verts x
  rcases le_total (x i) (x (i+1)) with hi|hi
  · rw [min_eq_left hi,max_eq_right hi]
    exact ⟨vert_mem _ _,vert_mem _ _⟩
  rw [min_eq_right hi,max_eq_left hi]
  exact ⟨vert_mem _ _,vert_mem _ _⟩

theorem separated {x : Loop k n} {y : Loop l n} (hc : ¬ (common x y).Nonempty) :
    Disjoint (verts x) (verts y) := by
  apply disjoint_left.mpr
  intro i hx hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact hc ⟨j,(common_iff ..).mpr hx⟩

theorem same_verts {x : Loop k n} {y : Loop l n} (he : edges y ⊆ edges x) :
    verts y = verts x := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [verts_card,verts_card,subset_length he])
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (arc_ends (he (arc_mem y j))).1

theorem same_term {x : Loop k n} {y : Loop l n} (he : edges y ⊆ edges x)
    (w : ℕ → ℝ) (g : Graph n) :
    term w x g * term w y g = term (fun k => w k^2) x g := by
  rw [term,term,term,adorned,adorned,adorned,same_verts he,mul_mul_mul_comm,event_mul,
    union_eq_left.mpr he,← sq]
  simp only [decoration,mark,← Finset.prod_pow]

end Weighted
end Visibility
