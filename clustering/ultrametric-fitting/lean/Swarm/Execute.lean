module
public import Swarm.Rational

@[expose] public section
namespace Fit.Rational
open Finset
variable {ι : Type} [LinearOrder ι]

/-- Scan ordered pairs of clusters, breaking ties by the lexicographic list order. -/
def choices (x : Data ι) (P : Forest ι) : Finset ((List ι) ×ₗ (List ι)) :=
  ((P ×ˢ P).filter fun z => z.1 ≠ z.2 ∧ rectQ z.1 z.2 x ≤ capQ z.1 z.2).image toLex

theorem choice_iff (x : Data ι) (P : Forest ι) (a b : List ι) :
    toLex (a,b) ∈ choices x P ↔ Ready (reals x) P a b := by
  simp [choices,Ready,lift_rect,lift_cap,and_assoc]

def settle (x : Data ι) (P : Forest ι) : Forest ι :=
  if h : (choices x P).Nonempty then
    let z := ofLex ((choices x P).min' h)
    settle x (fuse P z.1 z.2)
  else P
termination_by P.card
decreasing_by
  have hm : toLex (z.1,z.2) ∈ choices x P := min'_mem _ h
  have hr := (choice_iff x P _ _).mp hm
  exact fuse_lt hr.1 hr.2.1 hr.2.2.1

theorem settle_spec (x : Data ι) (P : Forest ι) : Stage (reals x) P (settle x P) := by
  rw [settle]
  split
  next h =>
    let z := ofLex ((choices x P).min' h)
    have hm : toLex (z.1,z.2) ∈ choices x P := min'_mem _ h
    have hr := (choice_iff x P _ _).mp hm
    exact .join hr (settle_spec x (fuse P z.1 z.2))
  next h =>
    exact .stop fun a b hr => h ⟨_, (choice_iff x P a b).mpr hr⟩
termination_by P.card
decreasing_by exact fuse_lt hr.1 hr.2.1 hr.2.2.1

variable [Fintype ι]

def scan (x : ℚ → Data ι) (S : Finset ℚ) : (ℚ → Forest ι) × Forest ι :=
  if h : S.Nonempty then
    let m := S.max' h
    let prev := scan x (S.erase m)
    let Q := settle (x m) prev.2
    (Function.update prev.1 m Q, Q)
  else (fun _ => singles ι, singles ι)
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset (S.max'_mem h))

theorem scan_spec (x : ℚ → Data ι) (X : ℝ → Mat ι) (hx : ∀ s : ℚ, X s = reals (x s))
    (S : Finset ℚ) :
    ∃ f, Run X (liftSet S) f (scan x S).2 ∧ ∀ s : ℚ, f s = (scan x S).1 s := by
  rw [scan]
  split
  next h =>
    let m := S.max' h
    let T := S.erase m
    let prev := scan x T
    let Q := settle (x m) prev.2
    obtain ⟨f,hr,hf⟩ := scan_spec x X hx T
    refine ⟨Function.update f (m:ℝ) Q,?_,?_⟩
    · have he : liftSet S = insert (m:ℝ) (liftSet T) := by
        rw [← lift_insert,insert_erase (S.max'_mem h)]
      rw [he]
      refine Run.step ?_ hr ?_
      · intro r hr'
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hr'
        exact Rat.cast_lt.mpr (S.lt_max'_of_mem_erase_max' h hu)
      · rw [hx]; exact settle_spec ..
    · intro s
      change Function.update f (m:ℝ) Q s = Function.update prev.1 m Q s
      by_cases hs : s = m
      · subst s; simp
      · rw [Function.update_of_ne (mt Rat.cast_inj.mp hs),Function.update_of_ne hs]
        exact hf _
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h]
    simp only [liftSet,image_empty]
    exact ⟨_,.start,fun _ => rfl⟩
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset (S.max'_mem ‹_›))

def meet (S : Finset ℚ) (g : ℚ → Forest ι) (e : ι × ι) :=
  S.filter fun r => ∃ a ∈ g r, e.1 ∈ a ∧ e.2 ∈ a

def level (S : Finset ℚ) (g : ℚ → Forest ι) : Data ι := fun e =>
  if h : (meet S g e).Nonempty then (meet S g e).min' h else 0

omit [Fintype ι] in
theorem lift_level {g : ℚ → Forest ι} {f : ℝ → Forest ι} (hf : ∀ r : ℚ, f r = g r)
    (S : Finset ℚ) (e : ι × ι) : first (liftSet S) f e = (level S g e : ℝ) := by
  classical
  have eq : hit (liftSet S) f e = liftSet (meet S g e) := by
    ext h
    simp only [hit,liftSet,meet,mem_filter,mem_image]
    unfold Same
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,ha⟩
      rw [hf] at ha
      exact ⟨q,⟨hq,ha⟩,rfl⟩
    · rintro ⟨q,⟨hq,ha⟩,rfl⟩
      rw [hf]; exact ⟨⟨q,hq,rfl⟩,ha⟩
  simp only [first,eq,level]
  by_cases h : (meet S g e).Nonempty
  · have k : (liftSet (meet S g e)).Nonempty := h.image _
    rw [dite_eq_left h,dite_eq_left k,lift_min _ h]
  · have k : ¬(liftSet (meet S g e)).Nonempty := by simp [liftSet,h]
    rw [dite_eq_right h,dite_eq_right k,Rat.cast_zero]

/-- Executable rounding. Evaluation at all edges can share this single scan. -/
def roundPlan (D : Data ι) (p : Plan ι) : Data ι :=
  let L := grid D
  let f := (scan (sep L p) L).1
  clean (level L f)

theorem round_trace (D : Data ι) (p : Plan ι) :
    ∃ f Q, Run (tail (grid (reals D)) (liftP p)) (grid (reals D)) f Q ∧
      reals (roundPlan D p) = output (reals D) f := by
  obtain ⟨f,hr,hf⟩ := scan_spec _ _ (lift_tail (grid D) p) (grid D)
  rw [lift_grid]
  refine ⟨f,_,hr,?_⟩
  funext e
  unfold output
  rw [lift_grid]
  unfold reals roundPlan
  simp only [clean,lift_level hf]
  split <;> simp

theorem round_verified (D : Data ι) (p : Plan ι)
    (hp : Optimal (grid (reals D)) (padded (reals D)) (liftP p)) :
    Computed (reals D) (reals (roundPlan D p)) ∧
      Guarantee (reals D) (reals (roundPlan D p)) := by
  obtain ⟨f,Q,hr,he⟩ := round_trace D p
  have hc : Computed (reals D) (reals (roundPlan D p)) := ⟨liftP p,f,Q,hp,hr,he⟩
  exact ⟨hc,hc.correct⟩

#print axioms settle_spec
#print axioms scan_spec
#print axioms round_verified
end Fit.Rational
end
