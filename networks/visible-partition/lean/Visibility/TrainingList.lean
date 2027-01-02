module
public import Visibility.MarkList
public import Visibility.GraphConsequences

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin
variable {L C : Type*} [Fintype L] [DecidableEq L] (M : SBM L) (π : Grouping L C)
    {t : ℝ}

/-- The spacing is independent of the target failure probability and of the
sample size. The list size may depend on the target failure probability. -/
theorem training_list (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ U : Graph n → (Fin m → L) → Mark (Fin n),
        1 - prob (M.joint n t) (fun z => covered (M.Separated π δ) (U z.2) z.1) ≤ ε := by
  obtain ⟨D⟩ := M.marker_exists π hl
  obtain ⟨b,hb,hu⟩ := M.bound
  refine ⟨D.gap/2,half_pos D.pos,?_⟩
  intro ε hε
  let η := D.gap/2*ε/2
  have hη : 0 < η := half_pos (mul_pos (half_pos D.pos) hε)
  have he := M.posterior_support ht _ tendsto_const_nhds _ D.cont 0
    (fun x hx => (D.zero x hx).le) _ hη
  have hd := ((step_zero (Fintype.card L:ℝ)).sqrt).const_mul (2*Fintype.card L*b)
  rw [Real.sqrt_zero,mul_zero] at hd
  obtain ⟨m,hm,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℕ)).and (he.and
    (hd.eventually_lt_const hη))).exists
  refine ⟨m,?_⟩
  filter_upwards [h₁] with n hn
  intro inst
  obtain ⟨U,hU⟩ := D.lists (n := n) hb.le hu hm t
  refine ⟨U,le_of_mul_le_mul_left ?_ (half_pos D.pos)⟩
  unfold η at hn h₂
  unfold rootStep at h₂
  linarith

theorem no_left_pair_of_equal (ht : 0 < t) (he : M.leftRel t = M.nowRel t) {a b : L}
    (h : (M.leftRel t).r a b) : ¬ M.Separates t a b :=
  M.no_current_pair ht (he ▸ h : (M.nowRel t).r a b)

theorem nonsplit_no_pair (ht : 0 < t) (h : t ∉ Splits M.leftRel) {a b : L}
    (he : (M.leftRel t).r a b) : ¬ M.Separates t a b :=
  M.no_left_pair_of_equal ht (Classical.byContradiction fun hn => h (M.different_split ht hn)) he

end SBM
end Visibility
