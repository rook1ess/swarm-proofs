module
public import Visibility.ColumnIso

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin
variable {L : Type*} {Y Z A : Type} [Fintype L] [Fintype Y] [Fintype Z] [Fintype A]

def Run (Y Z : Type) : ℕ → Type
  | 0 => Y
  | k+1 => Run Y Z k × Z

instance runFinite (Y Z : Type) [Fintype Y] [Fintype Z] : (k : ℕ) → Fintype (Run Y Z k)
  | 0 => (inferInstance : Fintype Y)
  | k+1 => @instFintypeProd (Run Y Z k) Z (runFinite Y Z k) inferInstance

def rounds (W : Side L Y) (U : Side L Z) : (k : ℕ) → Side L (Run Y Z k)
  | 0 => W
  | k+1 => (rounds W U k).append U

variable (W : Side L Y) (U : Side L Z) (V : Side L A)

def through : (k : ℕ) → ((W.append V).rounds U k).Iso ((W.rounds U k).append V)
  | 0 => Iso.refl _
  | k+1 => ((through k).prod (Iso.refl U)).trans (Iso.rotate (W.rounds U k) V U)

def Contains (U : Side L Z) (V : Side L A) :=
  ∃ (Y : Type) (inst : Fintype Y), letI := inst; ∃ W : Side L Y, Nonempty (U.Iso (V.append W))

omit [Fintype L] in
theorem contains_self : U.Contains U :=
  ⟨Unit,inferInstance,empty L,⟨(Iso.unit U).symm⟩⟩

omit [Fintype L] in
theorem contains_append (h : U.Contains V) : (U.append W).Contains V := by
  obtain ⟨Y,f,R,⟨he⟩⟩ := h
  exact ⟨Y × _,inferInstance,R.append W,⟨(he.prod (Iso.refl W)).trans (Iso.assoc V R W)⟩⟩

omit [Fintype L] in
theorem contains_last : (W.append U).Contains U := ⟨_,inferInstance,W,⟨Iso.comm W U⟩⟩

variable [DecidableEq L] (M : SBM L) (t : ℝ) (m n : ℕ) [NeZero m] [NeZero n]

theorem contains_mono (h : U.Contains V) :
    Astra.Refines ((W.append V).meanLaw M t m n) ((W.append U).meanLaw M t m n) := by
  obtain ⟨R,f,Q,⟨he⟩⟩ := h
  have hh := ((Iso.refl W).prod he).trans (Iso.assoc W V Q).symm
  rw [hh.mean_eq M t m n]
  exact (W.append V).mean_mono Q M t m n

theorem rounds_order (i j : ℕ) (hij : i ≤ j) :
    Astra.Refines ((W.rounds U i).meanLaw M t m n) ((W.rounds U j).meanLaw M t m n) := by
  induction j, hij using Nat.le_induction with
  | base => exact Astra.Refines.refl _
  | succ j _ ih => exact ih.trans ((W.rounds U j).mean_mono U M t m n)

end Side
end Visibility
