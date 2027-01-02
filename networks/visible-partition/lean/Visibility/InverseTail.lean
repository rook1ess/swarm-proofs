module
public import Visibility.RareSuccess

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open NoisyBit
variable {L A : Type*} [Fintype L] [Fintype A] (M : SBM L) (f : L → ℝ)
  {s : ℕ → ℝ} {t ε : ℝ}

/-- A quantitative consequence of sparse pinning. The success probability
is bounded by C/n uniformly over all scores, even at varying densities. -/
theorem invisible_tail (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (hz : energy f (M.rightLaw t).val = 0) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Score n,
      n*M.wins (s n) f ε x ≤ C := by
  classical
  obtain ⟨B,hB,hf⟩ := bounded f
  obtain ⟨α,ha,hp,hu,hc⟩ := small_cost M ht hs hz
    (hB.trans_le (le_max_left B ε)) (fun a => (hf a).trans (le_max_left ..))
    (show 0 < ε^2/16 by positivity)
  obtain ⟨C,hC,hv⟩ := NoisyBit.variance_bound M (NoisyBit.test ha) ht hs
  let K := α^2*(ε^2/16)
  let β := α*ε/4
  have hK : 0 < K := by unfold K; positivity
  have hb : 0 < β := by unfold β; positivity
  have hb' : |β| ≤ 1/2 := by
    rw [abs_of_pos hb]
    unfold β
    linarith [mul_le_mul_of_nonneg_left (le_max_right B ε) hp.le]
  refine ⟨2*(2+C/(2*K))/K,by positivity,?_⟩
  filter_upwards [hc,hv,eventually_gt_atTop (0:ℕ)] with n hc' hv' hn x
  rw [mul_assoc] at hc'
  have hgain : 2*K ≤ β*α*ε - 2*β^2 := by unfold K β; exact le_of_eq (by ring)
  exact win_bound M ha hb' (mul_pos hb hp) hK hc' hgain hv' (Nat.cast_pos.mpr hn) x

theorem current_tail [DecidableEq A] (π : Grouping L A) (ht : 0 < t)
    (hs : Tendsto s atTop (𝓝 t)) (hr : M.Classes π (M.rightLaw t).val)
    (h : ¬ M.Signal π f) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, M.opt (s n) f ε n ≤ C/n := by
  have h₀ := M.energy_signal π ht (M.right_max ht).1 hr f
  have hz := le_antisymm (le_of_not_gt fun hx => h (h₀.mp hx)) (energy_nonneg _ _)
  obtain ⟨C,hC,hv⟩ := M.invisible_tail f ht hs hz he
  refine ⟨C,hC,?_⟩
  filter_upwards [hv,eventually_gt_atTop (0:ℕ)] with n hv' hn
  exact (le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (hv' (M.best (s n) f ε n))

end SBM
end Visibility
