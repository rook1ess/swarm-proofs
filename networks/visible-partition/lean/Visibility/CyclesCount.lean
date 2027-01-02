module
public import Visibility.Cycle

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

namespace Cycles
open Finset
variable {k l n : ℕ}

theorem start_unique {x : Loop k n} {y z : Loop l n} (hy : edges y ⊆ edges x)
    (hz : edges z ⊆ edges x) (ha : y 0 = z 0) (hb : y 1 = z 1) : y = z := by
  let P := fun j => y j = z j ∧ y (j+1) = z (j+1)
  have hs (j) (h : P j) : P (j+1) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (arc_ends (hy (arc_mem y j))).2
    have h1 := neighbours hy hi
    have h2 := neighbours hz (hi.trans h.2)
    rw [add_sub_cancel_right] at h1 h2
    rw [h.1] at h1
    refine ⟨h.2,?_⟩
    have he : x (i-1) ≠ x (i+1) := x.injective.ne fun e => next₂_ne i (by
      rw [← e,sub_add_cancel])
    rcases h1 with ⟨a,b⟩|⟨a,b⟩ <;> rcases h2 with ⟨c,d⟩|⟨c,d⟩ <;>
      first | exact b.trans d.symm | exact (he (a.symm.trans c)).elim | exact (he (c.symm.trans a)).elim
  have hall := circulate hs (a := 0) (show P 0 from ⟨ha,by simpa using hb⟩)
  exact Function.Embedding.ext fun i => (hall i).1

def contained (x : Loop k n) (l : ℕ) : Finset (Loop l n) :=
  univ.filter fun y => edges y ⊆ edges x

theorem contained_card (x : Loop k n) (l : ℕ) :
    (contained x l).card ≤ (if k = l then 2*(k+3) else 0) := by
  split
  · let start := fun y : Loop l n => (y 0,y 1)
    let endpoint := fun z : Pos k × Bool =>
      if z.2 then (x z.1,x (z.1+1)) else (x (z.1+1),x z.1)
    have hi : Set.InjOn start (contained x l) := by
      intro y hy z hz he
      exact start_unique (mem_filter.mp hy).2 (mem_filter.mp hz).2
        (congrArg Prod.fst he) (congrArg Prod.snd he)
    have hs : (contained x l).image start ⊆ univ.image endpoint := by
      intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨i,_,he⟩ := mem_image.mp ((mem_filter.mp hy).2 (arc_mem y 0))
      rw [arc_eq,zero_add] at he
      rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact mem_image.mpr ⟨(i,true),mem_univ _,by simp [start,endpoint,h₁,h₂]⟩
      · exact mem_image.mpr ⟨(i,false),mem_univ _,by simp [start,endpoint,h₁,h₂]⟩
    rw [← card_image_of_injOn hi]
    exact (card_le_card hs).trans (card_image_le.trans (by
      simp [Fintype.card_prod,Pos,mul_comm]))
  · rename_i h
    have he : contained x l = ∅ := eq_empty_of_forall_notMem fun _ hy =>
      h (subset_length (mem_filter.mp hy).2)
    simp [he]

def common (x : Loop k n) (y : Loop l n) : Finset (Pos l) :=
  univ.filter (fun j => y j ∈ verts x)

@[simp] theorem common_iff (x : Loop k n) (y : Loop l n) (j : Pos l) :
    j ∈ common x y ↔ y j ∈ verts x := by simp [common]

theorem new_edges {x : Loop k n} {y : Loop l n}
    (hn : (common x y).Nonempty) (he : ¬ edges y ⊆ edges x) :
    ((common x y)ᶜ).card + 1 ≤ (edges y \ edges x).card := by
  by_cases h : common x y = univ
  · have hs : (edges y \ edges x).Nonempty := by
      exact sdiff_nonempty.mpr he
    simpa [h] using card_pos.mpr hs
  obtain ⟨i,hi,hi'⟩ := exit_edge hn h
  let A := insert i (common x y)ᶜ
  have hs : A.image (arc y) ⊆ edges y \ edges x := by
    intro e hmem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
    refine mem_sdiff.mpr ⟨arc_mem _ _,?_⟩
    intro hc
    have hh := arc_ends hc
    rcases mem_insert.mp hj with hj | hj
    · subst j; exact hi' ((common_iff ..).mpr hh.2)
    · exact (mem_compl.mp hj) ((common_iff ..).mpr hh.1)
  have hcard := card_le_card hs
  rw [card_image_of_injective _ (arc_injective y),show A = insert i (common x y)ᶜ from rfl,
    card_insert_of_notMem (by simpa using hi)] at hcard
  exact hcard

def shared (x : Loop k n) (l : ℕ) : Finset (Loop l n) :=
  univ.filter fun y => (common x y).Nonempty ∧ ¬ edges y ⊆ edges x

theorem shared_count (x : Loop k n) (s : Finset (Pos l)) :
    ((shared x l).filter (fun y => common x y = s)).card ≤
      (k+3)^s.card * n^(sᶜ).card := by
  let A := (shared x l).filter (fun y => common x y = s)
  let code : A → ((s → verts x) × (↥(sᶜ) → Fin n)) := fun y =>
    (fun i => ⟨y.val i.val,(common_iff x y.val i.val).mp
      (by rw [(mem_filter.mp y.property).2]; exact i.property)⟩,
     fun i => y.val i.val)
  have hi : Function.Injective code := by
    intro y z h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases hh : i ∈ s
    · exact congrArg (fun w => (w.1 ⟨i,hh⟩).val) h
    · exact congrArg (fun w => w.2 ⟨i,mem_compl.mpr hh⟩) h
  have he := Fintype.card_le_of_injective code hi
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,verts_card,
    Fintype.card_fin,A] using he

end Cycles
end Visibility
