module
public import Visibility.BatchBias

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

def signalVariance := probeRisk P W V (fieldMean P W V)

theorem sandwich_variance (h : ∀ x y, |V.direct x y| ≤ B) (k : ℕ) :
    (k:ℝ)^2*signalVariance P (later W V k) V ≤
      3*(k:ℝ)^2*variation P W V k ^ 2 + 2*k*B^2 +
        2*costVariance P W V k + costVariance P (later W V k) V k := by
  have he := sandwich_loss P W V h k (fieldMean P (later W V k) V)
  rw [centered_cost,centered_cost P W] at he
  obtain ⟨hl,hr⟩ := block_bias P W V k
  unfold signalVariance
  linarith only [he,hl,hr]

theorem batch_variance (h : ∀ x y, |V.direct x y| ≤ B) (hk : 0 < k)
    {D : ℝ} (h₁ : costVariance P W V k ≤ D)
    (h₂ : costVariance P (later W V k) V k ≤ D) :
    signalVariance P (later W V k) V ≤
      3*variation P W V k ^ 2 + (2*k*B^2 + 3*D)/(k:ℝ)^2 := by
  have hp : 0 < (k:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [sandwich_variance P W V h k,h₁,h₂]

omit [Fintype L] in
theorem direct_site {n : ℕ} [NeZero n] (H : Side L Y) (x : Labels n L) (z : Fin n × Y) :
    (site H n).direct x z = H.direct (x z.1) z.2 := by
  unfold Side.direct
  exact congrArg log (mul_div_mul_left ((H.kernel (x z.1)).weight z.2) (H.base.weight z.2)
    (uniform_full z.1).ne')

theorem graph_probe {n : ℕ} [NeZero n] [DecidableEq L] (H : Side L Y)
    (Q : FiniteLaw (Labels n L)) (A : Side (Labels n L) Z) :
    signalVariance Q A (site H n) =
      condition A.kernel (fun R => (H.average (SBM.emp R) -
        condition A.kernel (fun R' => H.average (SBM.emp R')) Q)^2) Q := by
  rw [signalVariance,probeRisk,fieldMean,
    show (site H n).info = fun R => H.average (SBM.emp R) from funext (site_info H)]

end MarkFlow
end Visibility
