module
public import Visibility.ShapeTest
public import Visibility.FamilyDecision

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
universe u
variable {L C : Type u} [Fintype L] [Fintype C] {M : SBM L} {Q : SBM C}
    {A : Test} {P : GraphLaw} {t : ℝ}

def Negative (P : GraphLaw) (A : Test) := Vanishes P A

def Positive (P : GraphLaw) (A : Test) := Vanishes P (fun n g => ¬ A n g)

theorem disjoint (h : Positive P A) (h' : Negative P A) : False :=
  (show Contiguous P P from fun _ hx => hx).no_test A h' h

open scoped Classical in
def bit (A : Test) : Parameter.{u} ℤ := fun _ _ M t =>
  if Negative (observe M t) A then 0 else 1

open scoped Classical in
def readBit (A : Test) : Statistic ℤ := fun n g => if A n g then 1 else 0

theorem consistent_zero (h : Negative P A) : Consistent P (readBit A) 0 := by
  intro ε hε
  refine SBM.event_subset h ?_
  intro n g hg
  by_contra he
  simp [readBit,he,not_lt_of_ge hε.le] at hg

theorem consistent_one (h : Positive P A) : Consistent P (readBit A) 1 := by
  intro ε hε
  refine SBM.event_subset h ?_
  intro n g hg he
  simp [readBit,he,not_lt_of_ge hε.le] at hg

def Settles (Q : SBM C) (A : Test) :=
  ∀ (J : Type u) [Fintype J] (N : SBM J) (t : ℝ), 0 < t → N.Matches Q t →
    Negative (observe N t) A ∨ Positive (observe N t) A

def gated (Q : SBM C) (A : Test) : Test :=
  fun n g => ¬ shapeTest Q n g ∨ A n g

theorem reject_null (hQ : Q.Matches Q 1) (h : Negative (observe Q 1) A) :
    Negative (observe Q 1) (gated Q A) := vanish_union hQ h

theorem reject_alt (h : Positive (observe M t) A) : Positive (observe M t) (gated Q A) :=
  SBM.event_subset h fun _ _ h' he => h' (Or.inr he)

theorem reject_mismatch (ht : 0 < t) (h : ¬ M.Matches Q t) :
    Positive (observe M t) (gated Q A) :=
  SBM.event_subset (SBM.mismatch M ht h) fun _ _ h' => not_not.mp fun he => h' (Or.inl he)

theorem estimable_gate (h : Settles Q A) : Estimable (bit.{u} (gated Q A)) := by
  classical
  refine ⟨readBit (gated Q A),fun J _ N s hs => ?_⟩
  unfold bit
  split
  · next hn => exact consistent_zero hn
  · next hn =>
    apply consistent_one
    by_cases hm : N.Matches Q s
    · rcases h J N s hs hm with he|he
      · exact (hn (vanish_union hm he)).elim
      · exact reject_alt he
    · exact reject_mismatch hs hm

theorem separates_bit (hQ : Q.Matches Q 1) (h : Settles Q A)
    (ha : Negative (observe Q 1) A) (hb : Positive (observe M 1) A) :
    ∃ F : Parameter.{u} ℤ, Estimable F ∧ F L M 1 ≠ F C Q 1 := by
  refine ⟨bit (gated Q A),estimable_gate h,?_⟩
  have hn : ¬ Negative (observe M 1) (gated Q A) := disjoint (reject_alt hb)
  rw [bit,bit,ite_eq_left (reject_null hQ ha),ite_eq_right hn]
  norm_num

end NoFinest
end Visibility
