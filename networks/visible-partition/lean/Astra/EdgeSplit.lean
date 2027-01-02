module

public import Astra.FreshRoot

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

variable {n : ℕ} (i : Fin n)

abbrev Away (i : Fin n) := {e : Edge n // e.val.1 ≠ i ∧ e.val.2 ≠ i}
abbrev BulkGraph (i : Fin n) := Obs (Away i)

def ray (j : Fin n) : Option (Edge n) :=
  if h : i < j then some ⟨(i,j),h⟩ else if h : j < i then some ⟨(j,i),h⟩ else none

def splitIndex : Option (Edge n) → Away i ⊕ Fin n
  | none => .inr i
  | some e =>
    if hl : e.val.1 = i then .inr e.val.2 else
    if hr : e.val.2 = i then .inr e.val.1 else .inl ⟨e,hl,hr⟩

def mergeIndex : Away i ⊕ Fin n → Option (Edge n)
  | .inl e => some e.val
  | .inr j => ray i j

def edgeEquiv : Away i ⊕ Fin n ≃ Option (Edge n) where
  toFun := mergeIndex i
  invFun := splitIndex i
  left_inv := by
    rintro (e|j)
    · simp [mergeIndex,splitIndex,e.property.1,e.property.2]
    rcases lt_trichotomy i j with h|h|h
    · simp [mergeIndex,ray,h,splitIndex]
    · simp [mergeIndex,ray,h,splitIndex]
    · simp [mergeIndex,ray,not_lt.mpr h.le,h,splitIndex,h.ne]
  right_inv := by
    rintro (_|⟨⟨j,k⟩,h⟩)
    · simp [splitIndex,mergeIndex,ray]
    change j < k at h
    by_cases hj : j=i
    · subst j; simp [splitIndex,mergeIndex,ray,h]
    by_cases hk : k=i
    · subst k; simp [splitIndex,mergeIndex,ray,h,h.ne,not_lt.mpr h.le]
    simp [splitIndex,mergeIndex,hj,hk]

def bitGraph : Bool × Graph n ≃ (Option (Edge n) → Bool) where
  toFun g e := e.elim g.1 g.2
  invFun f := (f none,fun e => f (some e))
  left_inv _ := rfl
  right_inv f := by ext e; cases e <;> rfl

def splitGraph : Bool × Graph n ≃ BulkGraph i × Obs (Fin n) :=
  bitGraph.trans (((edgeEquiv i).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Away i) (Fin n) Bool))

def padStar (w : Edge n → ℝ) (j : Fin n) := (ray i j).elim 1 w

theorem trial_split (w : Edge n → ℝ) (t : ℝ) (g : Bool × Graph n) :
    (coin t).weight g.1*(trial w t).weight g.2 =
    (trial (fun e : Away i => w e.val) t).weight (splitGraph i g).1 *
      (trial (padStar i w) t).weight (splitGraph i g).2 := by
  let f (e : Option (Edge n)) := (coin (t*e.elim 1 w)).weight (bitGraph g e)
  have h := Equiv.prod_comp (edgeEquiv i) f
  rw [Fintype.prod_sum_type,Fintype.prod_option] at h
  have he : f none = (coin t).weight g.1 := by simp [f]; rfl
  rw [he] at h
  exact h.symm

variable {L : Type} [Fintype L] (M : Model L)

theorem Model.padWeight (x : Labels n L) (j : Fin n) :
    padStar i (M.weights n x) j = if j=i then 1 else M.kernel (x j) (x i) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [padStar,ray,h,h.ne',weights,M.symmetric (x i) (x j)]
  · simp [padStar,ray,h]
  · simp [padStar,ray,not_lt.mpr h.le,h,h.ne,weights]

end Astra
