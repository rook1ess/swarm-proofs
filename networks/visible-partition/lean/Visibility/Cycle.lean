module
public import Visibility.Model
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

namespace Cycles
open Finset

/-- Length k+3 avoids zero, singletons and the two orientations of a doubled edge. -/
abbrev Pos (k : ℕ) := Fin (k+3)
abbrev Loop (k n : ℕ) := Pos k ↪ Fin n

variable {n k l : ℕ}

theorem next_ne (i : Pos k) : i+1 ≠ i := by
  exact fun h => one_ne_zero (add_left_cancel ((h.trans (add_zero i).symm)))

theorem next₂_ne (i : Pos k) : i+1+1 ≠ i := by
  intro he
  have hz : (1 : Pos k) + 1 = 0 := add_left_cancel
    ((add_assoc i 1 1).symm.trans (he.trans (add_zero i).symm))
  have hv := congrArg Fin.val hz
  have h1 : (1 : Pos k).val = 1 := by simp
  rw [Fin.val_add,h1,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem circulate {P : Pos k → Prop} (h : ∀ i, P i → P (i+1)) {a} (ha : P a) :
    ∀ j, P j := by
  have hs (i : Pos k) : P (a+i) := by
    induction i using Fin.induction with
    | zero => simpa using ha
    | succ i ih =>
      have he : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        rw [Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last i)]
        rfl
      rw [← he,← add_assoc]
      exact h _ ih
  intro j
  simpa using hs (j-a)

theorem exit_edge {A : Finset (Pos k)} (h : A.Nonempty) (hne : A ≠ univ) :
    ∃ i ∈ A, i+1 ∉ A := by
  obtain ⟨i,hi⟩ := h
  by_contra! hn
  exact hne (eq_univ_of_forall (circulate (P := fun a => a ∈ A) hn hi))

def arc (x : Loop k n) (i : Pos k) : Edge n :=
  ⟨(min (x i) (x (i+1)),max (x i) (x (i+1))),by
    have he : x (i+1) ≠ x i := x.injective.ne (next_ne i)
    change min _ _ < max _ _
    rcases lt_or_gt_of_ne he with h|h
    · rwa [min_eq_right h.le,max_eq_left h.le]
    · rwa [min_eq_left h.le,max_eq_right h.le]⟩

theorem arc_eq (x : Loop k n) (y : Loop l n) (i : Pos k) (j : Pos l) :
    arc x i = arc y j ↔
      (x i = y j ∧ x (i+1) = y (j+1)) ∨ (x i = y (j+1) ∧ x (i+1) = y j) := by
  simp only [arc,Subtype.mk.injEq,Prod.mk.injEq]
  generalize x i = a
  generalize x (i+1) = b
  generalize y j = c
  generalize y (j+1) = d
  simp only [min_def,max_def]
  split_ifs <;> omega

theorem arc_injective (x : Loop k n) : Function.Injective (arc x) := by
  intro i j h
  rcases (arc_eq x x i j).mp h with h|h
  · exact x.injective h.1
  · have he := x.injective h.1
    have hf := x.injective h.2
    exact (next₂_ne i (by rw [hf,← he])).elim

def edges (x : Loop k n) := univ.image (arc x)
def verts (x : Loop k n) := univ.image x

@[simp] theorem edges_card (x : Loop k n) : (edges x).card = k+3 := by
  rw [edges,card_image_of_injective _ (arc_injective x),card_univ,Fintype.card_fin]

@[simp] theorem verts_card (x : Loop k n) : (verts x).card = k+3 := by
  rw [verts,card_image_of_injective _ x.injective,card_univ,Fintype.card_fin]

theorem vert_mem (x : Loop k n) (i : Pos k) : x i ∈ verts x :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem arc_mem (x : Loop k n) (i : Pos k) : arc x i ∈ edges x :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem arc_ends {x : Loop k n} {y : Loop l n} {j : Pos l}
    (h : arc y j ∈ edges x) : y j ∈ verts x ∧ y (j+1) ∈ verts x := by
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  rcases (arc_eq x y i j).mp hi with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rw [← ha,← hb] <;> exact ⟨vert_mem x _,vert_mem x _⟩

theorem neighbours {x : Loop k n} {y : Loop l n} (h : edges y ⊆ edges x)
    {i : Pos k} {j : Pos l} (he : x i = y j) :
    (y (j-1) = x (i-1) ∧ y (j+1) = x (i+1)) ∨
      (y (j-1) = x (i+1) ∧ y (j+1) = x (i-1)) := by
  have hh : y (j-1) ≠ y (j+1) := by
    apply y.injective.ne
    intro e
    exact next₂_ne j (by rw [← e,sub_add_cancel])
  obtain ⟨a,_,ha⟩ := mem_image.mp (h (arc_mem y (j-1)))
  obtain ⟨b,_,hb⟩ := mem_image.mp (h (arc_mem y j))
  rw [arc_eq,sub_add_cancel,← he] at ha
  rw [arc_eq,← he] at hb
  have ht : y (j-1) = x (i-1) ∨ y (j-1) = x (i+1) := by
    rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← x.injective h₂,add_sub_cancel_right]; exact Or.inl h₁.symm
    · rw [← x.injective h₁]; exact Or.inr h₂.symm
  have hu : y (j+1) = x (i+1) ∨ y (j+1) = x (i-1) := by
    rcases hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← x.injective h₁]; exact Or.inl h₂.symm
    · rw [← x.injective h₂,add_sub_cancel_right]; exact Or.inr h₁.symm
  rcases ht with h₁|h₁ <;> rcases hu with h₂|h₂ <;> simp_all

theorem subset_length {x : Loop k n} {y : Loop l n} (h : edges y ⊆ edges x) : k = l := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (arc_ends (h (arc_mem y 0))).1
  have hsucc (a : Pos k) (ha : x a ∈ verts y) : x (a+1) ∈ verts y := by
    obtain ⟨j,_,hj⟩ := mem_image.mp ha
    rcases neighbours h hj.symm with hh|hh
    · rw [← hh.2]; exact vert_mem _ _
    · rw [← hh.1]; exact vert_mem _ _
  have hall := circulate (P := fun a => x a ∈ verts y) hsucc
    (a := i) (by rw [hi]; exact vert_mem _ _)
  have hs : verts x ⊆ verts y := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact hall j
  have ha := card_le_card hs
  have hb := card_le_card h
  simp only [verts_card,edges_card] at ha hb
  omega

end Cycles
end Visibility
