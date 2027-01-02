module
public import Visibility.AdmissibleShift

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


def directions (S : Set (Msg L)) (E : Dual L) : Submodule ℝ (L → ℝ) where
  carrier := {g | ∀ ⦃w⦄, Interior w → StableZero M S E w →
    ∀ s : ℝ, StableZero M S E (turn w (s • g))}
  zero_mem' := by
    intro w _ hw s
    rwa [smul_zero,turn_zero]
  add_mem' := by
    intro g h hg hh w hi hw s
    rw [smul_add,← turn_turn]
    exact hh (turn_interior hi _) (hg hi hw s) s
  smul_mem' := by
    intro r g hg w hi hw s
    rw [smul_smul]
    exact hg hi hw _

theorem direction_of_preserves (h₁ : E 1 = 0) (hg : Preserves S g) :
    g ∈ directions M S E := fun _ hi hw s => StableZero.real M h₁ hi hw hg s

theorem turns_of_direction (hg : g ∈ directions M S E) (hi : Interior w)
    (hw : StableZero M S E w) (n : ℕ) : StableZero M S E (turn w ((n:ℝ) • g)) :=
  hg hi hw n

theorem field_direction (h₁ : E 1 = 0)
    (hc : ∀ ⦃u v⦄, u ∈ S → v ∈ S → attach M u v ∈ S) (hv : v ∈ S) :
    logField M v ∈ directions M S E := by
  apply direction_of_preserves M h₁
  intro w hw
  rw [turn_field]
  exact hc hw hv

end Leaf
end Visibility
