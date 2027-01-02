module
public import Visibility.DecisionWindow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Menu
open Pin Grow
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) (M : SBM L) {s : ℕ → ℝ} {t u ε σ : ℝ}

theorem error_eventually (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → ∀ t : ℝ,
      |D.decision M t m n - M.sampleEval t m n D.test| ≤ ε := by
  obtain ⟨B,hB,h⟩ := D.coefficients
  have he := ((step_zero (Fintype.card L:ℝ)).sqrt).const_mul B
  rw [Real.sqrt_zero,mul_zero] at he
  filter_upwards [he.eventually_lt_const hε] with m hm
  intro n hn t
  have : NeZero n := ⟨hn.ne'⟩
  rw [D.decision_eq]
  exact (D.sampled_error hB.le h M t m).trans hm.le

theorem test_limit (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (hu : 0 < u) (hσ : (σ = 1 ∧ t < u) ∨ (σ = -1 ∧ u < t)) (hε : 0 < ε)
    (hz : ∀ μ, M.Maximizes u μ → σ * D.test μ ≤ ε/10) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, σ * M.sampleEval (s n) m n D.test ≤ ε := by
  let δ := ε/10
  have hd : 0 < δ := by unfold δ; positivity
  have he : 0 < 3*δ := by positivity
  obtain ⟨C,hC,h⟩ := M.sum_penalty hu (g := fun μ => σ * D.test μ - δ)
    ((continuous_const.mul D.test_cont).sub continuous_const)
    (fun μ hμ => sub_nonpos.mpr (hz μ hμ)) hd
  filter_upwards [eventually_gt_atTop (0:ℕ),h,D.error_eventually M hd] with m hm ha hb
  let a := fun k => σ * D.decision M (oldDensity k u) m k
  let b := fun n => σ * D.decision M (s n) m n
  let H := fun k => C * (M.pinnedCost u m k - (k:ℝ)*M.F u)
  have hw : Window a b (3*δ) := by
    unfold a b
    rcases hσ with ⟨rfl,h'⟩|⟨rfl,h'⟩
    · simpa only [one_mul] using D.upper_window M ht h' hs hm he
    · simpa only [neg_one_mul] using D.lower_window M hu h' hs hm he
  have hi : ∀ᶠ k : ℕ in atTop, a k + (H (k+1) - H k) ≤ 3*δ := by
    filter_upwards [ha,eventually_gt_atTop (0:ℕ)] with k hk hk'
    rw [SBM.sample_sub,SBM.sample_scale,SBM.sample_const _ _ hm hk'] at hk
    have hx := abs_le.mp (hb k hk' (oldDensity k u))
    unfold a H
    rw [Nat.cast_succ]
    rcases hσ with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith
  have hH := sublinear_of_limit (M.pinned_convergence hu hm) C
  filter_upwards [hw.bound he hH hi,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hx := abs_le.mp (hb n hn' (s n))
  unfold b δ at hn
  unfold δ at hx
  rcases hσ with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith

end Menu
end Visibility
