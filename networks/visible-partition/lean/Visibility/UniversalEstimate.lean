module
public import Visibility.BlankGraph
public import Visibility.UniversalSoft

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Net
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {t : ℝ}

theorem universal_rate (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    RootConsistent M estimateGraph (M.quotient π) t := by
  intro ε hε
  obtain ⟨R,hR,h⟩ := M.selected_fit π ht hl _ (half_pos hε)
  refine ⟨R,hR,?_⟩
  have he := (M.blank_rare ht).eventually_lt_const (half_pos hε)
  filter_upwards [h,he] with n hn hb
  let A := fun g => ¬ Fits (M.quotient π) t (rawEstimate n g) n R
  apply le_trans _ ((prob_union (M.law n t) A (fun g => g = blank n)).trans
    ((add_le_add hn hb.le).trans_eq (add_halves ε)))
  apply prob_mono
  intro g hg
  by_cases he : g = blank n
  · exact Or.inr he
  · rw [estimateGraph,ite_eq_right he] at hg
    exact Or.inl hg

/-- Unknown-parameter upper bounds in part II, at every fixed positive
density. The graph-only functions are identical for all input models. -/
theorem single_graph [DecidableEq L] (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    Tendsto (fun n => prob (M.law n t)
      (fun g => (estimateGraph n g).size = Fintype.card C)) atTop (𝓝 1) ∧
    RootConsistent M estimateGraph (M.quotient π) t ∧
    ∃ δ : ℝ, 0 < δ ∧ Vanishes (fun n => M.joint n t)
      (fun n z => ∃ a i, π.val a ≠ π.val i ∧ ¬ δ < labelGap a i (softLabels n) z) := by
  have h := M.universal_rate π ht hl
  exact ⟨h.dimension,h,M.universal_soft π ht hl⟩

def oneClass : Grouping L (Fin 1) :=
  ⟨fun _ => 0,fun _ => ⟨Classical.choice M.inhabited,Subsingleton.elim _ _⟩⟩

theorem blank_fit (n : ℕ) :
    Fits (M.quotient M.oneClass) 0 (estimateGraph n (blank n)) n 0 := by
  rw [estimate_blank]
  refine ⟨Equiv.refl (Fin 1),0,0,le_rfl,le_rfl,by simp,fun a => ?_,fun a i => ?_⟩
  · have hp := (M.quotient M.oneClass).prior.total
    rw [Fintype.sum_unique] at hp
    change |1 - (M.quotient M.oneClass).prior.weight a| ≤ 0
    rw [Subsingleton.elim a default,hp,sub_self,abs_zero]
  · simp [zeroEstimate]

theorem single_graph_zero (n : ℕ) :
    prob (M.law n 0) (fun g => g = blank n ∧ estimateGraph n g = zeroEstimate ∧
      Fits (M.quotient M.oneClass) 0 (estimateGraph n g) n 0) = 1 := by
  refine le_antisymm (prob_le _ _) ?_
  rw [← M.zero_blank n]
  apply prob_mono
  rintro g rfl
  exact ⟨rfl,estimate_blank n,M.blank_fit n⟩

end SBM
end Visibility
