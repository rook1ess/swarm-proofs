module
public import Visibility.HeldScore
public import Visibility.BatchLimit
public import Visibility.TrainingList

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout ScoreTest Pin
universe u

namespace SBM
variable {L : Type u} {C J : Type*} [Fintype L] [Fintype C] [DecidableEq C] [Fintype J]
    (M : SBM L) (π : Grouping L C) {k m : ℕ} [NeZero k] [NeZero m] {s ε δ b : ℝ}

def testError (f : L → ℝ) (s : ℝ) (H : Graph k → J → Mark (Fin k))
    (z : Sample k L × Batch L k m) :=
  ∑ j, (M.sampleGap π (fun _ => 1) s (fun g => H g j) z +
    M.sampleGap π f s (fun g => H g j) z)

theorem testError_nonneg (f : L → ℝ) (s : ℝ) (H : Graph k → J → Mark (Fin k))
    (z : Sample k L × Batch L k m) : 0 ≤ M.testError π f s H z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (discrepancy_pos _ _) (discrepancy_pos _ _)

theorem list_small (hs : 0 < s) (hc : M.Classes π (M.rightLaw s).val)
    (f : L → ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℕ × ℕ in atTop, ∀ [NeZero z.1] [NeZero z.2],
      ∀ H : Graph z.1 → J → Mark (Fin z.1),
      (M.splitLaw s z.1 z.2).expect (M.testError π f s H) ≤ ε := by
  let η := ε/(2*(Fintype.card J+1:ℝ))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [M.batch_small π hs hc (fun _ => 1) hη,M.batch_small π hs hc f hη]
    with z h₁ h₂
  intro _ _ H
  unfold testError
  rw [expect_sum]
  apply (Finset.sum_le_card_nsmul _ _ (η+η) (fun j _ => ?_)).trans
  · rw [Finset.card_univ,nsmul_eq_mul]
    have he : η * (2*(Fintype.card J+1:ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  · rw [expect_add]
    exact add_le_add (h₁ (fun g => H g j)) (h₂ (fun g => H g j))

theorem list_select (hs : 0 < s) (hu : ∀ a i, M.kernel a i ≤ b)
    {f : L → ℝ} (hf : M.Signal π f) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (I : Type u) [Fintype I] [Nonempty I],
      ∀ k m : ℕ, ∀ [NeZero k] [NeZero m], ∀ H : Graph k → I → Mark (Fin k),
        ∃ X : HeldScore k m, ∀ z : Sample k L × Batch L k m,
          covered (M.Separated π δ) (H z.1.2) z.1.1 →
          M.testError π f s H z ≤ ε → ε/scale C < testCorr f X z := by
  let K := spaced C s b δ
  let w := fun c => M.classMean π c f
  obtain ⟨e,he,h⟩ := decoder (w := w) (M.coarse_pos π) hf
    (spaced_compact C s b δ) (spaced_distinct hs hd)
  refine ⟨e,he,?_⟩
  intro I iI hI k m hk hm H
  obtain ⟨D,hD⟩ := h I
  refine ⟨chooseScore D H,fun z hz hgap => ?_⟩
  let A := fun i => observed (C := C) (H z.1.2 i) (leaves z.2)
  let B := fun i => signed (C := C) (H z.1.2 i) f z.2
  let Y := fun i => M.locations π s (H z.1.2 i) z.1.1
  have hx : ∃ i, Y i ∈ K := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,M.locations_spaced π hu hi⟩
  rw [chosen_corr]
  apply div_lt_div_of_pos_right _ (scale_pos C)
  apply hD A B Y (fun _ => M.locations_cube π hs _ _) hx
  apply le_trans _ hgap
  apply Finset.sum_le_sum
  intro i _
  apply add_le_add _ le_rfl
  unfold sampleGap
  rw [observation,M.target_one]
  unfold discrepancy
  exact Finset.sum_le_sum fun j _ => (abs_sub_comm _ _).le

end SBM
end Visibility
