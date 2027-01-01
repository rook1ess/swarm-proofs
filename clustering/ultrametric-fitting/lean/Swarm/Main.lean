module
public import Swarm.Input

@[expose] public section
noncomputable section
namespace Fit
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def output (D : Mat ι) (f : ℝ → Forest ι) := clean (first (grid D) f)

/-- Everything visible at the output interface. No off-diagonal positivity
is required of a competitor. The input is read only at ordered indices i<j. -/
structure Guarantee (D U : Mat ι) : Prop where
  ultra : Ultra U
  height : ∀ i j, i ≠ j → U (i,j) ∈ grid D
  positive : (∀ e ∈ edges ι, 0 < D e) → ∀ i j, i ≠ j → 0 < U (i,j)
  compare : ∀ V : Mat ι, Ultra V → sse D U ≤ 800 * sse D V

theorem strictly_positive (D : Mat ι) (h : ∀ e ∈ edges ι, 0 < D e)
    (i j : ι) (hne : i ≠ j) (s : ℝ) (hs : s ∈ grid D) : 0 < s := by
  have he : (edges ι).Nonempty := by
    rcases lt_or_gt_of_ne hne with hi | hi
    · exact ⟨(i,j),by simp [edges,hi]⟩
    · exact ⟨(j,i),by simp [edges,hi]⟩
  apply lt_of_lt_of_le _ (grid_floor _ _ hs)
  have hm : floorH D ∈ base D := min'_mem _ _
  rw [base,ite_eq_left he] at hm
  obtain ⟨e,h₁,h₂⟩ := mem_image.mp hm
  exact h₂ ▸ lt_max_of_lt_right (h e h₁)

variable {D : Mat ι} {p : Law ι} {f : ℝ → Forest ι} {Q : Forest ι}

theorem output_spec (hp : Feasible (grid D) p)
    (h : Run (tail (grid D) p) (grid D) f Q) :
    Ultra (output D f) ∧ (∀ i j, i ≠ j → output D f (i,j) ∈ grid D) ∧
      2 * sse D (output D f) ≤ 779 * cost (grid D) (padded D) p := by
  have l := h.layers hp
  have c := l.cut (grid_ne D)
  have hu := c.strong l
  have hd (i) : first (grid D) f (i,i) = floorH D := by
    have hh : floorH D ∈ grid D := mesh_sub _ (min'_mem _ _)
    exact le_antisymm ((c.iff_same _ hh i i).mpr ((l.good _ hh).toPartition.refl i))
      (grid_floor _ _ (c.mem _))
  refine ⟨clean_ultra hu (fun e => (floor_nn D).trans (grid_floor _ _ (c.mem e))),?_,?_⟩
  · intro i j he
    rw [output,clean,ite_eq_right he]
    exact c.mem _
  · rw [output,← loss_double D hu hd]
    exact rounding (padded D) (grid_ne D) hp h

/-- Any exact LP minimizer, every possible legal tie breaking. -/
theorem approximation (hp : Optimal (grid D) (padded D) p)
    (h : Run (tail (grid D) p) (grid D) f Q) : Guarantee D (output D f) := by
  obtain ⟨hu,hm,hr⟩ := output_spec hp.1 h
  refine ⟨hu,hm,fun he i j hn => strictly_positive D he i j hn _ (hm _ _ hn),?_⟩
  intro V hv
  have hg := grid_bound (padded D) (base_ne D) (base_nn D) (padded_mem D) hp (clamp_box D hv)
  have hn : 0 ≤ sse D V := sum_nonneg fun _ _ => sq_nonneg _
  unfold grid at hr
  linarith only [hr,hg,clamp_cost D hv,hn]

/-- The relational specification of the algorithm, including the LP and trace. -/
def Computed (D U : Mat ι) :=
  ∃ p f Q, Optimal (grid D) (padded D) p ∧ Run (tail (grid D) p) (grid D) f Q ∧
    U = output D f

theorem Computed.correct {U : Mat ι} (h : Computed D U) : Guarantee D U := by
  obtain ⟨_,_,_,hp,hr,rfl⟩ := h
  exact approximation hp hr

/-- Unconditional mathematical theorem for arbitrary finite real data. -/
theorem treefit_800 (D : Mat ι) : ∃ U, Computed D U ∧ Guarantee D U := by
  obtain ⟨p,hp⟩ := optimal_exists (padded D) (grid_ne D)
  obtain ⟨f,Q,hr⟩ := run_exists (tail (grid D) p) (grid D)
  exact ⟨_,⟨p,f,Q,hp,hr,rfl⟩,approximation hp hr⟩

theorem best_exists (D : Mat ι) : ∃ W, Ultra W ∧ ∀ V, Ultra V → sse D W ≤ sse D V := by
  have hab : floorH D ≤ ceilH D := min'_le _ _ (max'_mem _ _)
  obtain ⟨W,hw,ho⟩ := minimum (padded D) hab
  refine ⟨clean W,clean_ultra hw.2.1 (fun e => (floor_nn D).trans (hw.1.1 e)),?_⟩
  intro V hv
  have hc := (ho _ (clamp_box D hv)).trans (clamp_cost D hv)
  rw [loss_double D hw.2.1 hw.2.2] at hc
  linarith

/-- Explicit minimum version. -/
theorem treefit_min (D : Mat ι) : ∃ U W, Computed D U ∧ Ultra U ∧ Ultra W ∧
    (∀ V, Ultra V → sse D W ≤ sse D V) ∧ sse D U ≤ 800 * sse D W := by
  obtain ⟨U,hu,hg⟩ := treefit_800 D
  obtain ⟨W,hw,ho⟩ := best_exists D
  exact ⟨U,W,hu,hg.ultra,hw,ho,hg.compare _ hw⟩

#print axioms output_spec
#print axioms approximation
#print axioms Computed.correct
#print axioms treefit_800
#print axioms treefit_min
end Fit
end
end
