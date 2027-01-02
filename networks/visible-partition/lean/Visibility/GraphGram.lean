module
public import Visibility.LatentProjection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open NoiseFloor Dissipation Astra.Binary
variable (M : SBM L) {t b d : ℝ} (hd : 0 < d)
  (sm : Small (t/n) b) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

def graphMoment (t d b : ℝ) := 2*exp (2*t*b^2/d)

include hd in
theorem shift_graph (x : Labels n L) (a : L) (i : Fin n) (y : Graph n) :
    shift (M.network sm (fun s j => (hw s j).2)) x (edits x a i) y = M.editLR t x a i y := by
  have he := M.inside hd hw sm.pos sm.sparse
  change (M.channel t (update x i a)).weight y/(M.channel t x).weight y = _
  rw [M.law_product,M.law_product,output_density (he x) (he _),
    mul_div_cancel_left₀ _ (product_pos (he x) y).ne']
  rfl

include hd in
theorem graph_cross (x : Labels n L) (a : L) (i : Fin n) :
    cross (M.network sm (fun s j => (hw s j).2)) x (edits x a i) (edits x a i) ≤
      graphMoment t d b := by
  have h := M.edit_stars hd sm.top hw sm.pos sm.sparse x a
  rw [cross]
  simp only [shift_graph M hd sm hw,← sq]
  change (M.channel t x).expect (fun y => M.editLR t x a i y ^ 2) ≤ _
  rw [M.law_product]
  exact (le_add_of_nonneg_right (expect_nonneg _ fun y =>
    (one_div_pos.mpr (h.pos i y)).le)).trans (h.second i)

include hd in
theorem graph_gram :
    GramBound (M.network sm (fun s j => (hw s j).2)) (2*graphMoment t d b) := by
  intro x a u
  let S := fun i y => u i*M.editLR t x a i y
  have h := M.edit_stars hd sm.top hw sm.pos sm.sparse x a
  have hs (i) : LocalStar i (S i) := by
    intro g e v h₁ h₂
    simp only [S,h.star i g e v h₁ h₂]
  unfold weighted
  simp only [shift_graph M hd sm hw]
  change var (M.channel t x) (total S) ≤ _
  rw [var,M.law_product]
  apply (star_variance _ hs).trans
  rw [mul_assoc,mul_comm (graphMoment t d b),Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => star_cost h i (u i)) zero_le_two

include hd in
theorem graph_extended {A : Side (Labels n L) Y}
    (hA : Edits A C) (hc : 0 ≤ C) :
    GramBound ((M.network sm (fun s j => (hw s j).2)).append A)
      (2*graphMoment t d b + graphMoment t d b*C) :=
  (graph_gram M hd sm hw).append hA hc (graph_cross M hd sm hw)

end MarkFlow
end Visibility
