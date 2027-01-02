module
public import Visibility.ListSelect

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout ScoreTest Pin

theorem validate_bound {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    {A W : Ω → Prop} {F : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) (hf : ∀ x, 0 ≤ F x)
    (hw : ∀ x, A x → F x ≤ ε → W x) :
    ε * (prob P A - prob P W) ≤ P.expect F := by
  rw [prob,prob,← expect_sub,← expect_mul_left]
  apply expect_mono
  intro x
  by_cases ha : A x
  · by_cases h : W x
    · simpa [hit,ha,h] using hf x
    · have hh := lt_of_not_ge (fun he => h (hw x ha he))
      simpa [hit,ha,h] using hh.le
  · have he : hit A x = 0 := by simp [hit,ha]
    rw [he]
    exact (mul_nonpos_of_nonneg_of_nonpos hε.le
      (sub_nonpos.mpr (hit_mem W x).1)).trans (hf x)

namespace SBM
variable {L C I : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {s : ℝ}

theorem train_prob (k m : ℕ) (s : ℝ) (A : Sample k L → Prop) :
    prob (M.splitLaw s k m) (fun z => A z.1) = prob (M.joint k s) A := by
  rw [prob,splitLaw,expect_bind,prob]
  apply expect_congr
  intro z
  exact (M.spokes m s z.1).expect_const (hit A z)

def Held (s : ℝ) (f : L → ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ z : ℕ × ℕ in atTop,
    ∀ [NeZero z.1] [NeZero z.2], ∃ X : HeldScore z.1 z.2,
      1 - prob (M.splitLaw s z.1 z.2) (fun y => ε < testCorr f X y) ≤ η

theorem held_performance (hs : 0 < s) (hl : M.Classes π (M.leftLaw s).val)
    (hc : M.Classes π (M.rightLaw s).val) {f : L → ℝ} (hf : M.Signal π f) : M.Held s f := by
  classical
  have : Nonempty L := M.inhabited
  obtain ⟨b,_,hu⟩ := M.bound
  obtain ⟨δ,hδ,hlist⟩ := M.training_list π hs hl
  obtain ⟨ε,hε,hd⟩ := M.list_select π hs hu hf hδ
  refine ⟨ε/scale C,div_pos hε (scale_pos C),?_⟩
  intro η hη
  obtain ⟨r,hr⟩ := hlist _ (half_pos hη)
  let J := Fin r → L
  have hs' := M.list_small (J := J) π hs hc f (mul_pos hε (half_pos hη))
  filter_upwards [hs',left_sizes.eventually hr] with z hz hl'
  intro _ _
  obtain ⟨H,hH⟩ := hl'
  obtain ⟨X,hX⟩ := hd J z.1 z.2 H
  refine ⟨X,?_⟩
  let P := M.splitLaw s z.1 z.2
  let A := fun y : Sample z.1 L => covered (M.Separated π δ) (H y.2) y.1
  let W := fun y => ε/scale C < testCorr f X y
  have h := (validate_bound P (A := fun y => A y.1) (W := W) hε
    (M.testError_nonneg π f s H) hX).trans (hz H)
  have hh := le_of_mul_le_mul_left h hε
  unfold P at hh
  rw [M.train_prob] at hh
  change 1 - prob (M.joint z.1 s) A ≤ η/2 at hH
  change 1 - prob (M.splitLaw s z.1 z.2) W ≤ η
  linarith

end SBM
end Visibility
