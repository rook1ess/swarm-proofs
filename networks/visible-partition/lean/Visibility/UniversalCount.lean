module
public import Visibility.BestTrial

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Net
variable {L C : Type*} [Fintype L] [Fintype C] (M : SBM L) (π : Grouping L C) {t : ℝ}

theorem count_tight (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (M.law n t) (fun g => ¬ caught (Fintype.card C) B g) ≤ ε := by
  let ρ : Grouping L (Fin (Fintype.card C)) :=
    ⟨Fintype.equivFin C ∘ π.val,(Fintype.equivFin C).surjective.comp π.property⟩
  have hρ : M.Classes ρ (M.leftLaw t).val := fun a b =>
    ((Fintype.equivFin C).injective.eq_iff).trans (hl a b)
  let e := Fintype.equivFin L
  obtain ⟨B,hB⟩ := (M.effective e ht).pick_tight _ (M.effective_classes e ht ρ hρ)
  refine ⟨B,fun ε hε => ?_⟩
  filter_upwards [hB ε hε] with n hn
  rw [← M.effective_graph e ht]
  exact hn

/-- One deterministic sequence depending on the numbered graph alone.
The observed graph has the original Bernoulli law at t, and the count
is the number of classes of the canonical left partition. -/
theorem universal_count (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    Tendsto (fun n => prob (M.law n t) (fun g => Net.estimate n g = Fintype.card C))
      atTop (𝓝 1) := by
  obtain ⟨B,hB⟩ := M.count_tight π ht hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hB _ (half_pos hε)] with n hn
  let A := fun g => Net.estimate n g = Fintype.card C
  have he := (prob_mono (M.law n t) (A := fun g => ¬ A g)
    (B := fun g => ¬ caught (Fintype.card C) B g) fun _ h hc => h hc.2.1).trans hn
  rw [prob_compl] at he
  change dist (prob (M.law n t) A) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [prob_le (M.law n t) A]

end SBM
end Visibility
