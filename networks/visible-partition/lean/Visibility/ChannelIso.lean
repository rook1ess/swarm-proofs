module
public import Visibility.ExperimentChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin
namespace Side
variable {X Y Z A B : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]

structure Iso (W : Side X Y) (V : Side X Z) where
  e : Y ≃ Z
  channel : ∀ x y, (W.kernel x).weight y = (V.kernel x).weight (e y)
  base : ∀ y, W.base.weight y = V.base.weight (e y)

namespace Iso
variable {W : Side X Y} {V : Side X Z} {U : Side X A}

def refl (W : Side X Y) : W.Iso W := ⟨Equiv.refl _,fun _ _ => rfl,fun _ => rfl⟩

def symm (h : W.Iso V) : V.Iso W where
  e := h.e.symm
  channel x z := by rw [h.channel,h.e.apply_symm_apply]
  base z := by rw [h.base,h.e.apply_symm_apply]

def trans (h : W.Iso V) (d : V.Iso U) : W.Iso U :=
  ⟨h.e.trans d.e,fun x y => (h.channel x y).trans (d.channel _ _),
    fun y => (h.base y).trans (d.base _)⟩

def prod {R : Side X B} (h : W.Iso V) (d : U.Iso R) :
    (W.append U).Iso (V.append R) :=
  ⟨h.e.prodCongr d.e,fun x y => congrArg₂ (· * ·) (h.channel x y.1) (d.channel x y.2),
    fun y => congrArg₂ (· * ·) (h.base y.1) (d.base y.2)⟩

def assoc (W : Side X Y) (V : Side X Z) (U : Side X A) :
    ((W.append V).append U).Iso (W.append (V.append U)) :=
  ⟨Equiv.prodAssoc _ _ _,fun _ _ => mul_assoc _ _ _,fun _ => mul_assoc _ _ _⟩

def comm (W : Side X Y) (V : Side X Z) : (W.append V).Iso (V.append W) :=
  ⟨Equiv.prodComm _ _,fun _ _ => mul_comm _ _,fun _ => mul_comm _ _⟩

variable (h : W.Iso V) (P : FiniteLaw X)

theorem output (y : Y) :
    (P.output W.kernel).weight y = (P.output V.kernel).weight (h.e y) :=
  expect_congr P (fun x => h.channel x y)

theorem post (y : Y) :
    P.posterior W.kernel y = P.posterior V.kernel (h.e y) := by
  apply weights_ext
  intro x
  apply mul_left_cancel₀ (W.output_pos P y).ne'
  rw [FiniteLaw.bayes,h.output,FiniteLaw.bayes,h.channel]

include h in
theorem condition_eq (F : Eval X) : condition W.kernel F P = condition V.kernel F P := by
  apply Fintype.sum_equiv h.e
  intro y
  dsimp only
  rw [h.post,h.output]

include h in
theorem info_eq : W.info P = V.info P := by
  apply Fintype.sum_equiv h.e
  intro y
  dsimp only
  rw [h.output,h.base]

end Iso
end Side
end Visibility
