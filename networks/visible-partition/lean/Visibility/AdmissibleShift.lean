module
public import Visibility.LogShiftRay

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {w v : Msg L} {S : Set (Msg L)} {g : L → ℝ}

variable {E : Dual L} {a : L → ℝ}


def Preserves (S : Set (Msg L)) (g : L → ℝ) : Prop :=
  ∀ ⦃w⦄, w ∈ S → turn w g ∈ S

theorem Preserves.zero (S : Set (Msg L)) : Preserves S 0 := by
  intro w hw
  rwa [turn_zero]

theorem Preserves.add (hg : Preserves S g) (ha : Preserves S a) :
    Preserves S (g+a) := by
  intro w hw
  rw [← turn_turn]
  exact ha (hg hw)

theorem Preserves.nat (hg : Preserves S g) (n : ℕ) : Preserves S ((n:ℝ) • g) := by
  induction n with
  | zero => simpa using Preserves.zero S
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul]
    exact ih.add hg

/-- The zero condition persists under any additional admissible insertion. -/
def StableZero (S : Set (Msg L)) (E : Dual L) (w : Msg L) : Prop :=
  ∀ g, Preserves S g → E (logLink M (turn w g)) = 0

theorem StableZero.eval (hw : StableZero M S E w) : E (logLink M w) = 0 := by
  simpa only [turn_zero] using hw 0 (Preserves.zero S)

theorem StableZero.closed (S : Set (Msg L)) (E : Dual L) :
    IsClosed {w | StableZero M S E w} := by
  unfold StableZero
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (E.continuous.comp ((logLink M).continuous.comp (turn_cont g))) continuous_const

theorem StableZero.append (hw : StableZero M S E w) (hg : Preserves S g) :
    StableZero M S E (turn w g) := by
  intro a ha
  rw [turn_turn]
  exact hw _ (hg.add ha)

theorem StableZero.real (h₁ : E 1 = 0) (hi : Interior w)
    (hw : StableZero M S E w) (hg : Preserves S g) (s : ℝ) :
    StableZero M S E (turn w (s • g)) := by
  intro a ha
  rw [turn_turn,add_comm,← turn_turn]
  apply turn_extension M E h₁ (turn_interior hi a)
  intro n
  rw [turn_turn]
  exact hw _ (ha.add (hg.nat n))

end Leaf
end Visibility
