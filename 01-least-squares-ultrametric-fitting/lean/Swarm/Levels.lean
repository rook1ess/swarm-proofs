module
public import Swarm.Merge

@[expose] public section
noncomputable section
namespace Fit
open Finset TreeTail
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {L : Finset ℝ} {p : Law ι} {f : ℝ → Forest ι} {Q : Forest ι}
variable {x : ℝ → Mat ι}

/-- Binary merge trace on a strictly increasing sequence of thresholds.
The last field is the current partition, the middle one stores all visited partitions. -/
inductive Run (x : ℝ → Mat ι) : Finset ℝ → (ℝ → Forest ι) → Forest ι → Prop
  | start : Run x ∅ (fun _ => singles ι) (singles ι)
  | step {S : Finset ℝ} {s : ℝ} {g : ℝ → Forest ι} {P R : Forest ι} :
      (∀ r ∈ S, r < s) → Run x S g P → Stage (x s) P R →
      Run x (insert s S) (Function.update g s R) R

theorem run_exists (x : ℝ → Mat ι) (L : Finset ℝ) : ∃ f Q, Run x L f Q := by
  induction L using Finset.induction_on_max with
  | empty => exact ⟨_,_,.start⟩
  | insert s S h ih =>
    obtain ⟨g,P,hp⟩ := ih
    obtain ⟨R,hr⟩ := stage_exists (x s) P
    exact ⟨_,_,.step h hp hr⟩

structure Layers (x : ℝ → Mat ι) (L : Finset ℝ) (f : ℝ → Forest ι) : Prop where
  good : ∀ s ∈ L, Good (x s) (f s)
  stop : ∀ s ∈ L, Stopped (x s) (f s)
  nest : ∀ s ∈ L, ∀ t ∈ L, s ≤ t → Coarse (f s) (f t)

theorem Run.inv (h : Run x L f Q) (ha : Antitone x) :
    Layers x L f ∧ (∀ s ∈ L, Coarse (f s) Q) ∧
    (∀ t, (∀ s ∈ L, s ≤ t) → Good (x t) Q) := by
  induction h with
  | start => exact ⟨⟨by simp,by simp,by simp⟩,by simp,fun _ _ => singles_good _⟩
  | @step S s g P R lt _ st ih =>
    obtain ⟨l,k,u⟩ := ih
    obtain ⟨gr,pr,sr⟩ := st.spec (u s fun r hr => (lt r hr).le)
    have e (r) (hr : r ∈ S) : Function.update g s R r = g r :=
      Function.update_of_ne (lt r hr).ne _ _
    have toR : ∀ r ∈ insert s S, Coarse (Function.update g s R r) R := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · rw [Function.update_self]; exact fun _ _ => id
      · rw [e _ hr]; exact (k _ hr).trans pr
    refine ⟨⟨?_,?_,?_⟩,toR,?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · rwa [Function.update_self]
      · rw [e _ hr]; exact l.good _ hr
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · rwa [Function.update_self]
      · rw [e _ hr]; exact l.stop _ hr
    · intro r hr t ht hrt
      rcases mem_insert.mp ht with rfl | ht'
      · rw [Function.update_self]; exact toR _ hr
      rcases mem_insert.mp hr with rfl | hr
      · exact (not_le.mpr (lt t ht') hrt).elim
      · rw [e _ hr, e _ ht']; exact l.nest _ hr _ ht' hrt
    · intro t ht
      exact ⟨gr.toPartition, fun a hm => (gr.hist _ hm).mono (ha (ht s (mem_insert_self ..)))⟩

theorem Run.layers (h : Run (tail L p) L f Q) (hp : Feasible L p) :
    Layers (tail L p) L f := (h.inv (fun _ _ st => hp.anti st)).1

omit [DecidableEq ι] [Fintype ι] in
theorem tail_top (L : Finset ℝ) (p : Law ι) (hL : L.Nonempty) :
    tail L p (L.max' hL) = 0 := by
  funext e
  exact sum_eq_zero fun h hh => ite_eq_right (not_lt.mpr (L.le_max' _ hh))

omit [Fintype ι] in
theorem final_same {P : Forest ι} (hp : Partition P) (hs : Stopped 0 P) (i j : ι) :
    Same P i j := by
  obtain ⟨a,ha,hi⟩ := hp.cover i
  obtain ⟨b,hb,hj⟩ := hp.cover j
  by_cases h : a = b
  · subst b; exact ⟨a,ha,hi,hj⟩
  exfalso
  apply hs a b
  refine ⟨ha,hb,h,?_⟩
  simp [rect, List.sum_replicate, cap, delta]
  positivity

open scoped Classical in
def hit (L : Finset ℝ) (f : ℝ → Forest ι) (e : ι × ι) :=
  L.filter fun s => Same (f s) e.1 e.2

def first (L : Finset ℝ) (f : ℝ → Forest ι) : Mat ι := fun e =>
  if h : (hit L f e).Nonempty then (hit L f e).min' h else 0

structure Cut (L : Finset ℝ) (f : ℝ → Forest ι) (U : Mat ι) : Prop where
  mem : ∀ e, U e ∈ L
  iff_same : ∀ s ∈ L, ∀ i j, U (i,j) ≤ s ↔ Same (f s) i j

omit [Fintype ι] in
theorem Layers.cut (l : Layers (tail L p) L f) (hL : L.Nonempty) :
    Cut L f (first L f) := by
  classical
  have m := max'_mem L hL
  have hs := l.stop _ m
  rw [tail_top] at hs
  have hm (e : ι × ι) : (hit L f e).Nonempty :=
    ⟨_,mem_filter.mpr ⟨m,final_same (l.good _ m).toPartition hs e.1 e.2⟩⟩
  have hh (e : ι × ι) : first L f e ∈ L ∧ Same (f (first L f e)) e.1 e.2 := by
    unfold first
    rw [dite_eq_left (hm e)]
    exact mem_filter.mp (min'_mem _ (hm e))
  refine ⟨fun e => (hh e).1,fun s h i j => ⟨?_,?_⟩⟩
  · intro he
    exact l.nest _ (hh (i,j)).1 _ h he i j (hh (i,j)).2
  · intro he
    unfold first
    rw [dite_eq_left (hm _)]
    exact min'_le _ _ (mem_filter.mpr ⟨h,he⟩)

omit [DecidableEq ι] [Fintype ι] in
theorem Cut.strong {U : Mat ι} (c : Cut L f U) (l : Layers x L f) : Strong U := by
  have h (i j) : U (i,j) ≤ U (j,i) :=
    (c.iff_same _ (c.mem (j,i)) i j).mpr
      (((c.iff_same _ (c.mem (j,i)) j i).mp le_rfl).symm)
  refine ⟨fun i j => le_antisymm (h i j) (h j i),?_⟩
  intro i j k
  have hm : max (U (i,k)) (U (k,j)) ∈ L := by
    rcases max_choice (U (i,k)) (U (k,j)) with e | e <;> rw [e] <;> apply c.mem
  exact (c.iff_same _ hm i j).mpr ((l.good _ hm).toPartition.trans
    ((c.iff_same _ hm i k).mp (le_max_left ..)) ((c.iff_same _ hm k j).mp (le_max_right ..)))

#print axioms run_exists
#print axioms Run.inv
#print axioms Layers.cut
#print axioms Cut.strong
end Fit
end
end
