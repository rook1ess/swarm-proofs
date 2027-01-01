module
public import Swarm.Block

public section
/-!
Bridge from the original common-coordinate hypotheses to the block estimate.
Each row is a function on a finite list of column labels. Every column
satisfies the sibling condition on the SAME tree of rows.
-/
namespace TreeTail
noncomputable section

variable {ι : Type} {cols : List ι} {rows : List (ι → ℝ)}

@[expose] def col (j : ι) (a : List (ι → ℝ)) := a.map (fun f => f j)
def avgRows (cols : List ι) (a : List (ι → ℝ)) := a.map (ev cols)

inductive CommonTree (cols : List ι) : List (ι → ℝ) → Prop
  | leaf (f : ι → ℝ) : CommonTree cols [f]
  | join {l m : List (ι → ℝ)} : CommonTree cols l → CommonTree cols m →
      (∀ j ∈ cols, cross (col j l) (col j m) ≤ delta * (l.length : ℝ) * m.length) →
      CommonTree cols (l ++ m)

theorem ev_distance (cols : List ι) (f g : ι → ℝ) :
    |ev cols f - ev cols g| ≤ ev cols (fun j => |f j - g j|) := by
  apply abs_le.mpr
  constructor
  · have h := ev_mono cols (f := fun j => g j - f j) (g := fun j => |f j - g j|)
      (fun j _ => by rw [abs_sub_comm]; exact le_abs_self _)
    rw [ev_sub] at h
    linarith
  · rw [← ev_sub]
    exact ev_mono cols fun j _ => le_abs_self _

theorem cross_single (x : ℝ) (s : Leaves) :
    cross [x] s = total s (fun y => |x-y|) := by simp [cross, pair, total]

theorem cross_cons (x : ℝ) (l m : Leaves) :
    cross (x::l) m = total m (fun y => |x-y|) + cross l m := by simp [cross, pair, total]

theorem row_avg (cols : List ι) (f : ι → ℝ) (m : List (ι → ℝ)) :
    cross [ev cols f] (avgRows cols m) ≤ ev cols (fun j => cross [f j] (col j m)) := by
  induction m with
  | nil => simp [avgRows, col, cross_single, total, ev, List.sum_replicate]
  | cons g m ih =>
    have one (x y : ℝ) (l : Leaves) :
        cross [x] (y::l) = |x-y| + cross [x] l := by simp [cross_single, total]
    simp only [col, avgRows, List.map_cons, one, ev_add]
    exact add_le_add (ev_distance cols f g) ih

theorem cross_avg (cols : List ι) (l m : List (ι → ℝ)) :
    cross (avgRows cols l) (avgRows cols m) ≤
      ev cols (fun j => cross (col j l) (col j m)) := by
  induction l with
  | nil => simp [avgRows, col, cross, pair, total, ev, List.sum_replicate]
  | cons f l ih =>
    simp only [col, avgRows, List.map_cons, cross_cons, ev_add]
    simpa only [cross_single, col, avgRows] using add_le_add (row_avg cols f m) ih

theorem CommonTree.average (h : CommonTree cols rows) (hc : cols ≠ []) :
    Tree delta (avgRows cols rows) := by
  induction h with
  | leaf f => exact Tree.leaf (ev cols f)
  | @join l m _ _ hh ih jh =>
    unfold avgRows
    rw [List.map_append]
    refine Tree.join ih jh ((cross_avg cols l m).trans ?_)
    have h₁ := ev_mono cols (f := fun j => cross (col j l) (col j m))
      (g := fun _ => delta * (l.length : ℝ) * m.length) hh
    rw [ev_const cols hc] at h₁
    simpa only [N, List.length_map] using h₁

@[expose] def matrix (cols : List ι) (rows : List (ι → ℝ)) : List Leaves :=
  rows.map (fun f => cols.map f)

/-- Original two-coordinate bound under the sibling constraints. The average
is uniform within each row and then uniform over rows. Repeated values count
with their multiplicities. Separate row trees may be chosen for each row. -/
theorem rectangle_tail (h : CommonTree cols rows) (hc : cols ≠ [])
    (hr : ∀ f ∈ rows, Tree delta (cols.map f))
    (hu : ∀ f ∈ rows, ∀ j ∈ cols, 0 ≤ f j ∧ f j ≤ 1)
    (hm : mu (matrix cols rows) ≤ 11/12) :
    J (matrix cols rows) (2/3) ≤ 3/10 * mu (matrix cols rows) := by
  apply lemma_two _ hm
  constructor
  · intro l hl
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl
    exact hr f hf
  · have eq : means (matrix cols rows) = avgRows cols rows := by
      simp only [means, matrix, avgRows, List.map_map, Function.comp_def, mean_map]
    rw [eq]
    exact h.average hc
  · intro l hl x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hu f hf j hj

#print axioms rectangle_tail
end
end TreeTail
end
