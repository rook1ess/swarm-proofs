module
public import Visibility.HoldoutMoments

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout ScoreTest

theorem left_sizes : Tendsto (fun z : ℕ × ℕ => z.1) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  exact (eventually_ge_atTop (N,0)).mono fun _ h => h.1

theorem right_sizes : Tendsto (fun z : ℕ × ℕ => z.2) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  exact (eventually_ge_atTop (0,N)).mono fun _ h => h.2

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {s ε : ℝ}

def splitLaw (s : ℝ) (k m : ℕ) :=
  (M.joint k s).bind fun z => M.spokes m s z.1

def sampleGap {k m : ℕ} [NeZero k] [NeZero m] (f : L → ℝ) (s : ℝ)
    (H : Graph k → Mark (Fin k)) (z : Sample k L × Batch L k m) :=
  discrepancy (signed (H z.1.2) f z.2) (M.target π f s (H z.1.2) z.1.1)

set_option maxHeartbeats 600000 in
theorem batch_small (hs : 0 < s) (hc : M.Classes π (M.rightLaw s).val)
    (f : L → ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℕ × ℕ in atTop, ∀ [NeZero z.1] [NeZero z.2], ∀ H : Graph z.1 → Mark (Fin z.1),
      (M.splitLaw s z.1 z.2).expect (M.sampleGap π f s H) ≤ ε := by
  obtain ⟨B,hB,hf⟩ := bounded f
  obtain ⟨d,b,hd,hb,hu⟩ := M.two_sided_bound
  let q := (Fintype.card (Orders C):ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  let δ := ε/2/(q*B*s+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hp : q*(0+B*(0+s*δ)) < ε := by
    have he : δ*(q*B*s+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have ht := (step_zero (2*B)).comp right_sizes
  have ht' := (tendsto_natCast_atTop_atTop.const_div_atTop (2*s^2*b^2)).comp left_sizes
  have hh := (ht.add ((ht'.add_const (s*δ)).const_mul B)).const_mul q
  filter_upwards [hh.eventually_lt_const hp,left_sizes.eventually (M.markSpread_small π hs hc hδ),
    left_sizes.eventually (small_eventually hs hb)] with z ht₀ hmarkSpread hsmall
  intro _ _ H
  rw [splitLaw,expect_bind]
  apply (expect_mono (M.joint z.1 s) (f := fun x => (M.spokes z.2 s x.1).expect
    (fun y => M.sampleGap π f s H (x,y))) (fun x => M.batch_error (m := z.2) π hs hsmall.2
    (fun a i => (hu a i).2) f hB.le hf (H x.2) x.1)).trans
  rw [expect_mul_left,expect_add,expect_const,expect_mul_left,expect_add,expect_const,expect_mul_left]
  apply le_trans _ ht₀.le
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmarkSpread H) hs.le)) hB.le)) hq

end SBM
end Visibility
