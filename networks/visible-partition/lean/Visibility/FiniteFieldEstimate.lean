module
public import Visibility.FieldBudget

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

open ReplicaMetric SBM Astra.Binary
variable {n : ℕ} [NeZero n] [DecidableEq L] (M : SBM L) (R : Side L Y) (H : Side L Z)
  {t b d r : ℝ}

variable [Nonempty L]
universe v

/-- The error budget uses a true second derivative at the origin in a direction
of full rank. Its constants are independent of the initial finite site channel. -/
theorem finite_field_estimate {T : ℝ} (hT : 0 < T)
    (hd : 0 < d) (hb : d < b) (hb' : 1 ≤ b) (hr : 1 < r)
    (hs : tailRate d b r < 1) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (C : ℝ), (∀ g ∈ S, Box d b g) ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ {Z : Type v} [Fintype Z] (A : Side L Z),
      kappa M A t n ∈ Set.Icc (0:ℝ) (scale L^2*n) ∧
      HasDerivAt (fun s => graphCost M A s n) (graphSlope M A t n) t ∧
      |graphSlope M A t n - M.H (averageLaw M A t n)| +
        (graphDispersion M A t n hd b r +
         radius (errorMap M A ht.le (averageLaw M A t n)) hd b r ^ 2) ≤
      C*(√((1+kappa M A t n)/n) + graphVariance M A t n S) := by
  obtain ⟨S,K,hS,hK,hm⟩ := uniform_slope M hT hd hb hb' hr hs hw
  refine ⟨S,K*factor L,hS,by unfold factor;positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  filter_upwards [small_eventually hT hb',eventually_ge_atTop (N+2)] with m hn hm'
  cases m with
  | zero => omega
  | succ n =>
    have : NeZero n := ⟨by omega⟩
    intro _ s h₁ h₂ Z _ A
    have sm := hn.2.reduce (div_pos h₁ hn.1) (div_le_div_of_nonneg_right h₂ hn.1.le)
    have hu (a i) := (hw a i).2
    obtain ⟨hder,he⟩ := hN n (by omega) s h₁ h₂ A
    refine ⟨?_,hder,?_⟩
    · rw [kappa_eq M A sm hu]
      exact curvature_range M A sm hu le_rfl
    · rw [mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_left (score_error M A sm hu S) hK.le)

end MarkFlow
end Visibility
