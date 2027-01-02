module
public import Visibility.EvenPowers

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open NoFinest
variable {A L : Type*} [Fintype A] [Fintype L] {P : Mother A}
    {M : SBM L} {w : ℕ → ℝ} {π : L → A}

def directional (P : Mother A) (w : ℕ → ℝ) := test w (baseline P w)

theorem Extension.decision (h : Extension P M π) (hw : UnitWeight w)
    (h₂ : leading P (fun k => w k^2) = 1) :
    Negative (observe M 1) (directional P w) ∨ Positive (observe M 1) (directional P w) := by
  classical
  obtain ⟨f,hf⟩ := h.decompose hw
  by_cases h₁ : ∀ i, |f i| < 1
  · left
    apply negative hw (h.variance hw h₂)
    exact ⟨_,fun K => (hf K).trans_le (add_le_add le_rfl (excess_low h₁ K))⟩
  right
  push Not at h₁
  obtain ⟨i,hi⟩ := h₁
  apply positive hw (h.variance hw h₂)
  exact fun K => (add_le_add le_rfl (excess_high hi K)).trans_eq (hf K).symm

theorem direction_settles (hw : UnitWeight w) (h₂ : leading P (fun k => w k^2) = 1) :
    Settles P.parent (directional P w) := by
  intro J _ N t ht hm
  obtain ⟨ρ,hρ⟩ := extend_matches ht hm
  exact transfer_decision ht (hρ.decision hw h₂)

theorem parent_negative (hw : UnitWeight w) (h₂ : leading P (fun k => w k^2) = 1) :
    Negative (observe P.parent 1) (directional P w) := by
  classical
  apply negative hw ((parent_extension P).variance hw h₂)
  refine ⟨0,fun K => ?_⟩
  simp only [predicted,baseline,parent_trace,add_zero,le_refl]

end Weighted
end Visibility
