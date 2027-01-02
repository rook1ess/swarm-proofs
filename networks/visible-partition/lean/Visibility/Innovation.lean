module
public import Visibility.PinnedSpread

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin
namespace Side
variable {X Y Z A I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype I]
    (W : Side X Y) (V : Side X Z) (P : FiniteLaw X)

theorem factor_output :
    P.output (W.append V).kernel =
      (P.output W.kernel).bind (fun y => (P.posterior W.kernel y).output V.kernel) :=
  weights_ext (W.split_output V P)

theorem increment_deviation (c d : ℝ) :
    condition W.kernel (fun Q => |V.info Q - (d-c)|) P ≤
      (W.append V).deviation P d + W.deviation P c := by
  rw [condition,deviation,deviation,W.factor_output V P,expect_bind,← expect_add]
  apply expect_mono
  intro y
  let Q := P.posterior W.kernel y
  let p := Q.output V.kernel
  have he : V.info Q - (d-c) =
      p.expect (fun z => (W.append V).score P (y,z) - d) - (W.score P y - c) := by
    simp only [score_append,expect_sub,expect_add,expect_const]
    have hh : p.expect (V.score Q) = V.info Q := rfl
    change _ = W.score P y + p.expect (V.score Q) - _ - _
    rw [hh];ring
  change |V.info Q - _| ≤ _
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (abs_expect_sum _ _) le_rfl)

variable [DecidableEq A] (p : FiniteLaw I) (U : I → X → A)

theorem pinned_increment (m : ℕ) :
    sample p U P W.kernel m (fun Q =>
      |V.info Q - ((W.append V).pinned P p U m - W.pinned P p U m)|) ≤
      (W.append V).spread P p U m + W.spread P p U m := by
  rw [sample,condition_pins,spread,spread,← pins_add]
  exact pins_mono _ _ _ _ fun Q => W.increment_deviation V Q _ _

theorem Iso.pinned_eq {W : Side X Y} {V : Side X Z} (h : W.Iso V)
    (P : FiniteLaw X) (p : FiniteLaw I) (U : I → X → A) (m : ℕ) :
    W.pinned P p U m = V.pinned P p U m := by
  rw [pinned,pinned,funext h.info_eq]

theorem Iso.spread_eq {W : Side X Y} {V : Side X Z} (h : W.Iso V)
    (P : FiniteLaw X) (p : FiniteLaw I) (U : I → X → A) (m : ℕ) :
    W.spread P p U m = V.spread P p U m := by
  simp only [spread,h.pinned_eq,h.deviation_eq]

theorem mean_absolute (m : ℕ) (hm : 0 < m) (F : Eval X) (c : ℝ)
    (hc : sample p U P W.kernel m F = c) :
    sample p U P W.kernel m (fun Q => |F Q-c|) =
      2 * sample p U P W.kernel m (fun Q => max (F Q-c) 0) := by
  have he (Q) : |F Q-c| = 2 * max (F Q-c) 0 - (F Q-c) := by
    rcases le_total (F Q-c) 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    · rw [max_eq_left h,abs_of_nonneg h];ring
  rw [funext he,Pin.sample_sub,Pin.sample_sub,Pin.sample_mul,Pin.sample_const _ _ _ _ hm,hc]
  ring

end Side
end Visibility
