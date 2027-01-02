module
public import Visibility.TrueTemplate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Net Holdout RecoveryFit
namespace SBM
variable {q m H : ℕ} [NeZero m] (M : SBM (Fin q)) (E : Experiment)
    (π : Grouping (Fin q) (Fin E.claim)) {ε : ℝ}

theorem anchor_spread (hl : M.Classes π (M.leftLaw 1).val) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
    (M.joint (E.front m) E.u).expect (fun z => M.markSpread π (E.anchor m z.2) z.1) ≤ ε := by
  have hq : 0 < q := Fintype.card_fin q ▸ @Fintype.card_pos (Fin q) _ M.inhabited
  have hδ : 0 < ε/(q:ℝ) := by positivity
  have he := eventually_all.mpr (fun a => M.uniform_invisible
    (M.invisible_of_support (M.posterior_support E.u_pos) _
      (M.diff_zero E.u_pos (i := a) (j := point π (π.val a))
        (M.now_left E.u_pos E.u_lt ((hl a _).mp (point_eq π (π.val a)).symm)))) hδ)
  filter_upwards [E.front_large.eventually he] with m hm
  intro inst
  unfold markSpread
  rw [expect_sum]
  apply (Finset.sum_le_card_nsmul Finset.univ _ (ε/(q:ℝ)) (fun a _ => ?_)).trans
  · rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  exact ((M.joint (E.front m) E.u).expect_congr
    (M.difference_score a (point π (π.val a)) (E.anchor m))).le.trans (hm a _)

def unready (H : ℕ) (z : Sample (E.front m) (Fin q)) :=
  E.flag m z.2 ∧ ¬ (M.Separated π E.spacing (E.anchor m z.2) z.1 ∧
    Within ((M.planted E π z).position H) π (radius H))

theorem ready_high (hl : M.Classes π (M.leftLaw 1).val) (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
    prob (M.joint (E.front m) E.u) (M.unready E π H) ≤ ε := by
  have hd := half_pos (radius_pos hH)
  filter_upwards [M.anchor_separated E π hl (half_pos hε),
    M.anchor_spread E π hl (mul_pos hd (half_pos hε))] with m h₁ h₂
  intro inst
  let W := fun z : Sample (E.front m) (Fin q) =>
    E.flag m z.2 ∧ ¬ M.Separated π E.spacing (E.anchor m z.2) z.1
  let F := fun z : Sample (E.front m) (Fin q) => M.markSpread π (E.anchor m z.2) z.1
  let P := M.joint (E.front m) E.u
  have hw : prob P W ≤ ε/2 := @h₁ inst
  have hf : P.expect F ≤ radius H/2*(ε/2) := @h₂ inst
  have h : radius H/2*(prob P (M.unready E π H) - prob P W) ≤ P.expect F := by
    apply validate_bound P hd (fun z => M.markSpread_nonneg _ _ _)
    intro z hz hs
    exact ⟨hz.1,fun he => hz.2 ⟨he,M.planted_within E π hs⟩⟩
  change prob P (M.unready E π H) ≤ ε
  linarith only [hw,le_of_mul_le_mul_left (h.trans hf) hd]

end SBM
end Visibility
