module
public import Swarm.Algorithm

@[expose] public section
namespace Fit.Rational
open Finset FM
variable {ι : Type} [LinearOrder ι]

/-- One unit per recursive merge of settle. -/
def joins (x : Data ι) (P : Forest ι) : ℕ :=
  if h : (choices x P).Nonempty then
    let z := ofLex ((choices x P).min' h)
    joins x (fuse P z.1 z.2) + 1
  else 0
termination_by P.card
decreasing_by
  have hm : toLex (z.1,z.2) ∈ choices x P := min'_mem _ h
  have hr := (choice_iff x P _ _).mp hm
  exact fuse_lt hr.1 hr.2.1 hr.2.2.1

theorem joins_bound (x : Data ι) (P : Forest ι) :
    joins x P + (settle x P).card ≤ P.card := by
  rw [joins,settle]
  split
  next h =>
    let z := ofLex ((choices x P).min' h)
    have hm : toLex (z.1,z.2) ∈ choices x P := min'_mem _ h
    have hr := (choice_iff x P _ _).mp hm
    have hi := joins_bound x (fuse P z.1 z.2)
    have hl := fuse_lt hr.1 hr.2.1 hr.2.2.1
    change joins x (fuse P z.1 z.2) + 1 + (settle x (fuse P z.1 z.2)).card ≤ P.card
    omega
  next => simp
termination_by P.card
decreasing_by exact fuse_lt hr.1 hr.2.1 hr.2.2.1

theorem settle_ne (x : Data ι) {P : Forest ι} (h : P.Nonempty) : (settle x P).Nonempty := by
  suffices ∀ Q, Stage (reals x) P Q → P.Nonempty → Q.Nonempty from
    this _ (settle_spec _ _) h
  intro Q st
  clear h
  induction st with
  | stop => exact id
  | join _ _ ih => exact fun _ => ih (insert_nonempty ..)

variable [Fintype ι]

def merges (x : ℚ → Data ι) (S : Finset ℚ) : ℕ :=
  if h : S.Nonempty then
    let m := S.max' h
    let T := S.erase m
    merges x T + joins (x m) (scan x T).2
  else 0
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset (S.max'_mem h))

theorem merge_budget (x : ℚ → Data ι) (S : Finset ℚ) :
    merges x S + (scan x S).2.card ≤ Fintype.card ι ∧
    (Nonempty ι → (scan x S).2.Nonempty) := by
  rw [merges,scan]
  split
  next h =>
    let m := S.max' h
    let T := S.erase m
    let P := (scan x T).2
    obtain ⟨h₁,h₂⟩ := merge_budget x T
    change merges x T + joins (x m) P + (settle (x m) P).card ≤ _ ∧
      (Nonempty ι → (settle (x m) P).Nonempty)
    rw [add_assoc]
    exact ⟨(Nat.add_le_add_left (joins_bound (x m) P) _).trans h₁,fun h => settle_ne _ (h₂ h)⟩
  next =>
    constructor
    · simpa [singles] using (card_image_le (s := (univ : Finset ι)) (f := fun i => [i]))
    · rintro ⟨i⟩
      exact ⟨[i],by simp [singles]⟩
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset (S.max'_mem ‹_›))

theorem merge_count (x : ℚ → Data ι) (S : Finset ℚ) : merges x S ≤ Fintype.card ι - 1 := by
  obtain ⟨h,k⟩ := merge_budget x S
  cases isEmpty_or_nonempty ι with
  | inl he => simp at h; omega
  | inr he => have := card_pos.mpr (k he); omega

theorem grid_size (D : Data ι) (h : (edges ι).Nonempty) :
    (grid D).card ≤ 20 * (edges ι).card :=
  (mesh_card _).trans (Nat.mul_le_mul_left _ (base_card _ h))

theorem lenProd {α β : Type} (l : List α) (s : List β) :
    (l.product s).length = l.length * s.length := List.length_product l s

theorem num_vars (L : Finset ℚ) :
    (vars ι L).card ≤ Fintype.card ι ^ 2 * L.card + 1 := by
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply (List.toFinset_card_le _).trans
  apply (List.dedup_sublist _).length_le.trans
  simp [pairs,points,lenProd,sq]

theorem num_rows (D : Data ι) (L : Finset ℚ) :
    (rows D L).length =
      Fintype.card ι ^ 2 * (2 + L.card * 2) +
      L.card * (Fintype.card ι * 2 + Fintype.card ι ^ 3) + 1 := by
  simp [rows,edgeRows,layerRows,eqRows,List.length_flatMap,List.sum_replicate,
    pairs,points,lenProd,smul_eq_mul]
  ring

#print axioms merge_count
#print axioms grid_size
#print axioms num_vars
#print axioms num_rows
end Fit.Rational
end
