module
public import Swarm.Size

@[expose] public section
/-!
An operation count for the literal Cartesian product implementation. One
visit evaluates "choices". A dense pass includes self-pairs, even where the
actual inequality test can short-circuit. No CPU cost is assigned to the LP.
-/
namespace Fit.Rational
open Finset FM
variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem size_sum {P : Forest ι} (h : Partition P) : ∑ a ∈ P, a.length = Fintype.card ι := by
  have k := h.sum (fun _ => 1)
  simp [List.sum_replicate] at k
  exact_mod_cast k.symm

/-- One pass through every rectangle visits exactly n² ordered leaf pairs. -/
theorem pass_size {P : Forest ι} (h : Partition P) :
    (∑ a ∈ P, ∑ b ∈ P, a.length * b.length) = Fintype.card ι ^ 2 := by
  rw [← sum_mul_sum,size_sum h,pow_two]

omit [Fintype ι] in
def passes (x : Data ι) (P : Forest ι) : ℕ :=
  if h : (choices x P).Nonempty then
    let z := ofLex ((choices x P).min' h)
    passes x (fuse P z.1 z.2) + 1
  else 1
termination_by P.card
decreasing_by
  have hm : toLex (z.1,z.2) ∈ choices x P := min'_mem _ h
  have hr := (choice_iff x P _ _).mp hm
  exact fuse_lt hr.1 hr.2.1 hr.2.2.1

omit [Fintype ι] in
theorem passes_eq (x : Data ι) (P : Forest ι) : passes x P = joins x P + 1 := by
  rw [passes,joins]
  split
  next h =>
    let z := ofLex ((choices x P).min' h)
    have hm : toLex (z.1,z.2) ∈ choices x P := min'_mem _ h
    have hr := (choice_iff x P _ _).mp hm
    exact congrArg (· + 1) (passes_eq x (fuse P z.1 z.2))
  next => rfl
termination_by P.card
decreasing_by exact fuse_lt hr.1 hr.2.1 hr.2.2.1

def visits (x : ℚ → Data ι) (S : Finset ℚ) : ℕ :=
  if h : S.Nonempty then
    let m := S.max' h
    let T := S.erase m
    visits x T + passes (x m) (scan x T).2
  else 0
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset (S.max'_mem h))

theorem visits_eq (x : ℚ → Data ι) (S : Finset ℚ) : visits x S = merges x S + S.card := by
  rw [visits,merges]
  split
  next h =>
    let m := S.max' h
    let T := S.erase m
    change visits x T + passes (x m) (scan x T).2 =
      merges x T + joins (x m) (scan x T).2 + S.card
    have he : T.card = S.card - 1 := card_erase_of_mem (S.max'_mem h)
    rw [visits_eq x T,passes_eq]
    have := card_pos.mpr h
    omega
  next h => simp [not_nonempty_iff_eq_empty.mp h]
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset (S.max'_mem ‹_›))

theorem visits_bound (x : ℚ → Data ι) (S : Finset ℚ) :
    visits x S ≤ S.card + (Fintype.card ι - 1) := by
  rw [visits_eq,add_comm]
  exact Nat.add_le_add_left (merge_count ..) _

/-- Dense number of summands in recomputing separation probabilities across
every ordered leaf pair of each pass. -/
def terms (x : ℚ → Data ι) (S : Finset ℚ) :=
  visits x S * Fintype.card ι ^ 2 * S.card

theorem terms_bound (x : ℚ → Data ι) (S : Finset ℚ) :
    terms x S ≤ (S.card + (Fintype.card ι - 1)) * Fintype.card ι ^ 2 * S.card :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (visits_bound ..))

/-- The actual LP reduction and a bound on the subsequent dense scan count.
The oracle contract states correctness only, without a time postulate. -/
theorem reduction {engine : Engine (Var ι)} (he : Exact engine)
    (D : Data ι) (hn : (edges ι).Nonempty) :
    let n := Fintype.card ι
    let H := (grid D).card
    let p := plan engine (padded D) (grid D)
    H ≤ 20 * (edges ι).card ∧
    (vars ι (grid D)).card ≤ n^2*H + 1 ∧
    (rows (padded D) (grid D)).length = n^2*(2+H*2) + H*(n*2+n^3) + 1 ∧
    (∀ r ∈ rows (padded D) (grid D), BoundedRow (scaleD D) (2^widthD D) r) ∧
    terms (sep (grid D) p) (grid D) ≤ (H + (n-1))*n^2*H ∧
    Guarantee (reals D) (reals (fitWith engine D)) :=
  ⟨grid_size D hn,num_vars _,num_rows ..,all_rows_bound _,terms_bound ..,
    (fitWith_correct he D).2⟩

#print axioms pass_size
#print axioms visits_bound
#print axioms reduction
end Fit.Rational
end
