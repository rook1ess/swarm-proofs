module
public import Mathlib

@[expose] public section
/-!
A small executable reference LP solver via Fourier–Motzkin elimination.
All variables are nonnegative. A row means b + c · x ≥ 0.
The implementation does not have a polynomial time bound.
-/
namespace Fit.FM
open Finset
variable {α : Type}

structure Row (α : Type) where
  b : ℚ
  c : α → ℚ

def evalQ (S : Finset α) (x : α → ℚ) (r : Row α) := r.b + ∑ i ∈ S, r.c i * x i
noncomputable def valR (S : Finset α) (x : α → ℝ) (r : Row α) : ℝ :=
  r.b + ∑ i ∈ S, (r.c i : ℝ) * x i

noncomputable def realX (x : α → ℚ) : α → ℝ := fun i => x i

def Valid (S : Finset α) (R : List (Row α)) (x : α → ℝ) :=
  (∀ i ∈ S, 0 ≤ x i) ∧ ∀ r ∈ R, 0 ≤ valR S x r

variable {S : Finset α} {R : List (Row α)} {x : α → ℝ} {j : α}

theorem cast_eval (S : Finset α) (z : α → ℚ) (r : Row α) :
    (evalQ S z r : ℝ) = valR S (realX z) r := by simp [valR,evalQ,realX]

def mix (j : α) (l u : Row α) : Row α :=
  ⟨l.c j * u.b - u.c j * l.b, fun i => l.c j * u.c i - u.c j * l.c i⟩

theorem mix_val (S : Finset α) (x : α → ℝ) (j : α) (l u : Row α) :
    valR S x (mix j l u) =
    (l.c j:ℝ) * valR S x u - (u.c j:ℝ) * valR S x l := by
  simp only [mix,valR,Rat.cast_sub,Rat.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

/-- Keeping the upper rows in the reduced coordinates accounts for x_j ≥ 0. -/
def project (j : α) (R : List (Row α)) :=
  (R.filter (fun u => decide (u.c j ≤ 0))) ++
  (R.filter (fun l => decide (0 < l.c j))).flatMap fun l =>
    (R.filter (fun u => decide (u.c j < 0))).map (mix j l)

theorem mem_project {r : Row α} : r ∈ project j R ↔
    (r ∈ R ∧ r.c j ≤ 0) ∨ ∃ l ∈ R, 0 < l.c j ∧ ∃ u ∈ R, u.c j < 0 ∧ mix j l u = r := by
  simp [project,List.mem_flatMap,and_assoc]

variable [DecidableEq α]

theorem val_insert (hj : j ∉ S) (r : Row α) (x : α → ℝ) :
    valR (insert j S) x r = valR S x r + (r.c j:ℝ) * x j := by
  unfold valR; rw [sum_insert hj]; ring

theorem project_valid (hj : j ∉ S) (h : Valid (insert j S) R x) :
    Valid S (project j R) x := by
  refine ⟨fun i hi => h.1 i (mem_insert_of_mem hi),fun r hr => ?_⟩
  rcases mem_project.mp hr with ⟨hu,hc⟩ | ⟨l,hl,hcl,u,hu,hcu,rfl⟩
  · have e := h.2 r hu
    rw [val_insert hj] at e
    linarith only [e,mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr hc : (r.c j:ℝ) ≤ 0)
      (h.1 j (mem_insert_self ..))]
  · have a := mul_nonneg (Rat.cast_nonneg.mpr hcl.le : (0:ℝ) ≤ l.c j) (h.2 u hu)
    have b := mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr hcu.le : (u.c j:ℝ) ≤ 0) (h.2 l hl)
    rw [val_insert hj] at a b
    rw [mix_val]
    linarith only [a,b]

/-- The greatest lower bound imposed by positive rows and by nonnegativity. -/
def lower (j : α) (S : Finset α) (R : List (Row α)) (z : α → ℚ) : ℚ :=
  ((R.filter fun r => decide (0 < r.c j)).map fun r => -evalQ S z r / r.c j).foldr max 0

theorem fold_max (l : List ℚ) :
    0 ≤ l.foldr max 0 ∧ (∀ v ∈ l, v ≤ l.foldr max 0) ∧
    (l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons,List.mem_cons]
    refine ⟨ih.1.trans (le_max_right ..),?_,?_⟩
    · rintro v (rfl | hv)
      · exact le_max_left ..
      · exact (ih.2.1 _ hv).trans (le_max_right ..)
    · rcases max_choice a (l.foldr max 0) with e | e
      · exact .inr (.inl e)
      · rw [e]; exact ih.2.2.imp_right Or.inr

omit [DecidableEq α] in
theorem lower_spec (j : α) (S : Finset α) (R : List (Row α)) (z : α → ℚ) :
    let v : ℝ := lower j S R z
    0 ≤ v ∧ (∀ l ∈ R, 0 < l.c j → 0 ≤ valR S (realX z) l + (l.c j:ℝ) * v) ∧
    (v = 0 ∨ ∃ l ∈ R, 0 < (l.c j:ℝ) ∧ valR S (realX z) l + (l.c j:ℝ) * v = 0) := by
  let A := (R.filter fun r => decide (0 < r.c j)).map fun r => -evalQ S z r / r.c j
  obtain ⟨hn,hm,ha⟩ := fold_max A
  change 0 ≤ ((A.foldr max 0:ℚ):ℝ) ∧ _
  refine ⟨Rat.cast_nonneg.mpr hn,?_,?_⟩
  · intro l hl hc
    have e := hm _ (List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true hc⟩,rfl⟩)
    have k := (Rat.cast_le (K := ℝ)).mpr e
    rw [Rat.cast_div,Rat.cast_neg,cast_eval,div_le_iff₀ (Rat.cast_pos.mpr hc)] at k
    change 0 ≤ valR S (realX z) l + (l.c j:ℝ) * ((A.foldr max 0:ℚ):ℝ)
    linarith
  · change ((A.foldr max 0:ℚ):ℝ) = 0 ∨ ∃ l ∈ R, 0 < (l.c j:ℝ) ∧
        valR S (realX z) l + (l.c j:ℝ) * ((A.foldr max 0:ℚ):ℝ) = 0
    rcases ha with ha | ha
    · left; simp [ha]
    obtain ⟨l,hl,he⟩ := List.mem_map.mp ha
    have k : 0 < (l.c j:ℝ) := Rat.cast_pos.mpr (of_decide_eq_true (List.mem_filter.mp hl).2)
    refine .inr ⟨l,(List.mem_filter.mp hl).1,k,?_⟩
    rw [← he,Rat.cast_div,Rat.cast_neg,cast_eval,mul_div_cancel₀ _ k.ne',add_neg_cancel]

def extend (j : α) (S : Finset α) (R : List (Row α)) (z : α → ℚ) :=
  Function.update z j (lower j S R z)

theorem extend_valid {z : α → ℚ} (hj : j ∉ S) (h : Valid S (project j R) (realX z)) :
    Valid (insert j S) R (realX (extend j S R z)) := by
  obtain ⟨hn,hm,ha⟩ := lower_spec j S R z
  have he (i) (hi : i ∈ S) : realX (extend j S R z) i = realX z i := by
    simp [realX,extend,Function.update_of_ne (show i ≠ j by grind)]
  have hj' : realX (extend j S R z) j = (lower j S R z:ℝ) := by simp [realX,extend]
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rwa [hj']
    · rw [he _ hi]; exact h.1 _ hi
  · intro r hr
    have hu : valR S (realX (extend j S R z)) r = valR S (realX z) r := by
      unfold valR
      exact congrArg _ (sum_congr rfl fun i hi => by rw [he _ hi])
    rw [val_insert hj,hu,hj']
    rcases lt_trichotomy 0 (r.c j) with hc | hc | hc
    · exact hm _ hr hc
    · have q := h.2 r (mem_project.mpr (.inl ⟨hr,hc.ge⟩))
      rw [← hc,Rat.cast_zero,zero_mul,add_zero]; exact q
    rcases ha with ha | ⟨l,hl,hc',heq⟩
    · rw [ha,mul_zero,add_zero]
      exact h.2 r (mem_project.mpr (.inl ⟨hr,hc.le⟩))
    · have k := h.2 (mix j l r) (mem_project.mpr (.inr
        ⟨l,hl,Rat.cast_pos.mp hc',r,hr,hc,rfl⟩))
      rw [mix_val] at k
      apply nonneg_of_mul_nonneg_right _ hc'
      linarith only [k,congrArg (fun w : ℝ => (r.c j:ℝ) * w) heq]

#print axioms project_valid
#print axioms extend_valid
end Fit.FM
end
