module
public import Visibility.DecisionLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t ε : ℝ}

/-- All maximizing laws just to the right approach the same extremal law. -/
theorem near_right (ht : 0 < t) {g : Law L → ℝ} (hg : Continuous g)
    (hr : g (M.rightLaw t).val ≤ 0) (hε : 0 < ε) :
    ∃ u : ℝ, t < u ∧ ∀ μ, M.Maximizes u μ → g μ ≤ ε := by
  let U := {μ | g μ < ε} ∪ {μ | M.H μ < M.topH t}
  have ho : IsOpen U := (isOpen_lt hg continuous_const).union (isOpen_lt M.H_cont continuous_const)
  have ha : ∀ μ, M.Maximizes t μ → μ ∈ U := by
    intro μ hμ
    rcases (M.le_topH ht.le hμ).eq_or_lt with he|he
    · rw [M.top_unique ht μ ⟨hμ,he⟩]
      exact Or.inl (hr.trans_lt hε)
    · exact Or.inr he
  obtain ⟨u,hu,hh⟩ := ((right_gt t).and ((M.near_maximizers ht ho ha).filter_mono (right_near t))).exists
  refine ⟨u,hu,fun μ hμ => ?_⟩
  obtain ⟨h₁,h₂⟩ := M.slope_bounds ht hu (M.right_max ht) hμ
  rw [(M.right_top ht).2] at h₁
  exact le_of_lt ((hh μ hμ).resolve_right (not_lt.mpr (h₁.trans h₂)))

theorem near_left (ht : 0 < t) {g : Law L → ℝ} (hg : Continuous g)
    (hl : g (M.leftLaw t).val ≤ 0) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u < t ∧ ∀ μ, M.Maximizes u μ → g μ ≤ ε := by
  let U := {μ | g μ < ε} ∪ {μ | M.H (M.leftLaw t).val < M.H μ}
  have ho : IsOpen U := (isOpen_lt hg continuous_const).union (isOpen_lt continuous_const M.H_cont)
  have ha : ∀ μ, M.Maximizes t μ → μ ∈ U := by
    intro μ hμ
    have h := M.left_least ht μ hμ
    rcases (M.H_mono h).eq_or_lt with he|he
    · rw [← M.ordered_H_eq ht (M.left_max ht).1 hμ.1 h he]
      exact Or.inl (hl.trans_lt hε)
    · exact Or.inr he
  obtain ⟨u,hp,hu,hh⟩ := (((eventually_gt_nhds ht).filter_mono (left_near t)).and
    ((left_lt t).and ((M.near_maximizers ht ho ha).filter_mono (left_near t)))).exists
  refine ⟨u,hp,hu,fun μ hμ => ?_⟩
  obtain ⟨h₁,h₂⟩ := M.slope_bounds hp hu hμ (M.left_max ht)
  exact le_of_lt ((hh μ hμ).resolve_right (not_lt.mpr (h₁.trans h₂)))

end SBM

namespace Menu
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) (M : SBM L) {s : ℕ → ℝ} {t ε : ℝ}

theorem upper_test (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t)) (hε : 0 < ε)
    (hr : D.test (M.rightLaw t).val ≤ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, M.sampleEval (s n) m n D.test ≤ ε := by
  obtain ⟨u,hu,hh⟩ := M.near_right ht D.test_cont hr (by positivity : 0 < ε/10)
  simpa only [one_mul] using D.test_limit M ht hs (ht.trans hu) (σ := 1)
    (Or.inl ⟨rfl,hu⟩) hε (by simpa only [one_mul] using hh)

theorem lower_test (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t)) (hε : 0 < ε)
    (hl : 0 ≤ D.test (M.leftLaw t).val) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, M.sampleEval (s n) m n (fun μ => -1*D.test μ) ≤ ε := by
  obtain ⟨u,hp,hu,hh⟩ := M.near_left ht (g := fun μ => -1*D.test μ)
    (continuous_const.mul D.test_cont) (by simpa using hl) (by positivity : 0 < ε/10)
  simp only [SBM.sample_scale]
  exact D.test_limit M ht hs hp (Or.inr ⟨rfl,hu⟩) hε hh

end Menu
end Visibility
