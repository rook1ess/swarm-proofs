module
public import Visibility.GroupsVisible
public import Visibility.ShortCycles

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! At a split the classes have to be taken just above the density. The classes of
the canonical laws at the density itself are not enough in general. -/

namespace Critical
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- At the critical density of the model with intensities 6 and 2, a split, the
quotient by the classes of the right law can be told apart from the model. -/
theorem split_quotient_fails (π : Grouping Bool C)
    (hl : model.Classes π (model.rightLaw 4).val) :
    ¬ Mutual (observe model 4) (observe (model.quotient π) 4) := by
  intro hm
  have hs (a b : C) : a = b := by
    obtain ⟨x,rfl⟩ := π.property a
    obtain ⟨y,rfl⟩ := π.property b
    exact (hl x y).mpr (critical_same (model.right_max (by norm_num : (0:ℝ) < 4)).1 x y)
  have : Unique C := ⟨⟨π.val true⟩,fun a => hs _ _⟩
  let e : C ≃ Fin 1 := Equiv.ofUnique C (Fin 1)
  have h₁ : SBM.renamed π e = collapse := Subtype.ext (funext fun _ => Subsingleton.elim _ _)
  have h₂ : observe (model.quotient π) 4 = observe erased 4 := by
    rw [← model.renamed_observe π e,h₁]
    rfl
  rw [h₂] at hm
  have h₃ := (hm Cycles.decideAlt).mpr Cycles.short_test.1
  have h₄ := h₃.add Cycles.short_test.2
  have h₅ (n : ℕ) : prob (observe model 4 n) (Cycles.decideAlt n)+
      prob (observe model 4 n) (fun g => ¬ Cycles.decideAlt n g) = 1 := by
    rw [prob,prob,← expect_add]
    refine (expect_congr _ fun g => ?_).trans (expect_const _ 1)
    by_cases h : Cycles.decideAlt n g <;> simp [hit,h]
  simp only [h₅,add_zero] at h₄
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₄)

end Critical
end Visibility
