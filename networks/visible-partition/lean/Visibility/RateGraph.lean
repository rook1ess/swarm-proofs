module
public import Visibility.WindowControl
public import Visibility.OrderedFamily
public import Visibility.MeanOrder
public import Visibility.RateContact

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The price of a finite graph with a Poisson clock as a convex function of the
intensity, its slope, and the order of the laws along the clock.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary Ordered
universe u v
variable {L : Type u} [Fintype L] [DecidableEq L] {Y : Type v} [Fintype Y]
  {Z : Type*} [Fintype Z] (M : SBM L) (W : Side L Y) (H : Side L Z)
  {n : ℕ} [NeZero n] {d b r t : ℝ} (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)

def markCap (H : Side L Z) := ‖costTest H‖

def clockGain (z : ℝ) :=
  observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n (MarkFlow.site H n).info z

def clockBend (z : ℝ) :=
  curvature (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n z

omit [DecidableEq L] in
theorem average_cap (μ : Law L) : H.average μ ≤ markCap H :=
  (le_abs_self _).trans (eval_absolute (costTest H) μ)

theorem clock_gain {z : ℝ} (hz : 0 ≤ z) :
    clockGain M W H sm hu z = H.average (clockLaw M W H n t z) :=
  score_from_mean M W H sm hu hz H

theorem clock_price :
    Price (priceGraph M W H n t) (clockGain M W H sm hu) (clockBend M W H sm hu) (markCap H) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hl : Limited (excess (MarkFlow.site H n) (MarkFlow.site H n).info) :=
    Limited.difference (MarkFlow.site H n) (F := (MarkFlow.site H n).info) (bound_exists _)
  refine ⟨fun z _ => priceGraph_deriv M sm W H hu z,fun z _ => width_deriv _ _ _ _ z,
    fun z hz => curvature_nonneg _ _ _ hn hz,fun z hz => ?_,fun z hz => ?_,?_,?_⟩
  · exact observed_nonneg _ _ _ hn hz (bound_exists _) fun Q => (MarkFlow.site H n).info_pos Q
  · rw [clock_gain M W H sm hu hz]
    exact average_cap H _
  · obtain ⟨B,hB,h⟩ := hl
    rw [continuous_iff_continuousAt]
    intro z
    exact ((observed_deriv (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n hB h
      z).const_mul (n:ℝ)).continuousAt
  · obtain ⟨B,hB,h⟩ := hl
    refine ⟨n*B,fun z hz => mul_le_mul_of_nonneg_left ?_ hn⟩
    exact observed_le _ _ _ hn hz ⟨B,hB,h⟩ fun Q => (le_abs_self _).trans (h Q)

omit [DecidableEq L] in
theorem window_size (z s : ℝ) :
    window (clockGain M W H sm hu) (clockBend M W H sm hu) n z s = windowSize M W H sm hu z s :=
  rfl

include sm hu in
/-- More observations refine the law of the messages. -/
theorem clock_mono {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') :
    Astra.Refines (clockLaw M W H n t z) (clockLaw M W H n t z') := by
  intro f hf
  let F : C(Msg L,ℝ) := ⟨f,hf.1⟩
  let G := fun Q : FiniteLaw (Labels n L) => Star.eval F (emp Q)
  have hG : ∀ Q, |G Q| ≤ ‖F‖ := fun Q => eval_absolute F (emp Q)
  let g := observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n G
  have hd (x : ℝ) := observed_deriv (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
    (norm_nonneg F) hG x
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hg : g z ≤ g z' := by
    rcases hzz.eq_or_lt with h|h
    · rw [h]
    obtain ⟨ξ,hξ,he⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    have h₁ : 0 ≤ (n:ℝ)*observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
        (excess (MarkFlow.site H n) G) ξ := by
      apply mul_nonneg hn
      apply observed_nonneg _ _ _ hn (hz.trans hξ.1.le)
        (Limited.difference (MarkFlow.site H n) ⟨_,norm_nonneg F,hG⟩)
      intro Q
      exact sub_nonneg.mpr (empirical_jensen Q (MarkFlow.site H n).kernel hf)
    rw [he] at h₁
    have h₂ := (div_nonneg_iff.mp h₁).resolve_right (fun h₃ => by linarith only [h₃.2,h])
    linarith only [h₂.1]
  change Star.eval F _ ≤ Star.eval F _
  rw [clock_eval M W H sm hu hz F,clock_eval M W H sm hu (hz.trans hzz) F]
  exact hg

end Rate
end Visibility
