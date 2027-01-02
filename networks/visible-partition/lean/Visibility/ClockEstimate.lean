module
public import Visibility.ClockLoss

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
universe v u
open Real Visibility.Star
variable {L : Type u} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable {T U D s z : ℝ}


theorem clock_estimate (hD : 0 ≤ D) (hT : 0 < T) (hU : 0 ≤ U)
    (hd : 0 < d) (hl : d < 1) (hb : 1 < b) (hr : 1 < r)
    (hs : tailRate d b r < 1) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (R : S → Side L Bool) (C : ℝ), 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ sm : Small (t/n) b, ∀ {O : Type v} [Fintype O] (W : Side L O), MomentBound W D →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
      let hu := fun a i => (hw a i).2
      let G := baseData M W sm hu
      let H := MarkFlow.site (simultaneous R) n
      clockLoss M W (simultaneous R) sm hu ht z hd r ≤
        C * clockError (M.iid n) G H n z s := by
  obtain ⟨S,R,C,hc,h⟩ := clock_approximants.{v} M hD hT hU hd hl hb hr hs hw
  refine ⟨S,R,C,hc,?_⟩
  filter_upwards [h] with n he
  intro _ t ht ht' sm O _ W hW z s hsp hz huz hu G H
  apply le_of_forall_pos_le_add
  intro ε hε
  exact le_of_tendsto (loss_limit M W (simultaneous R) sm hu hd hw ht
    (hsp.trans_le hz).le (hl.trans hb).le hr)
      (he t ht ht' sm W hW z s hsp hz huz ε hε)

variable (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)

omit [Nonempty L] in
theorem clock_dispersion_nonneg (hz : 0 ≤ z) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    0 ≤ clockDispersion M W H sm hu z hd r :=
  observed_nonneg _ _ _ (Nat.cast_nonneg n) hz (limited_scatter hd hb hr _) (fun _ => sq_nonneg _)

include sm hu in
omit [Nonempty L] in
theorem clock_initial :
    clockLaw M W H n t 0 = averageLaw M W t n := by
  apply Visibility.Star.ext_law
  intro f
  rw [clock_eval M W H sm hu le_rfl,observed_zero,test_mean M W sm hu f]

omit [Nonempty L] in
theorem clock_loss_zero (ht : 0 < t) (hd : 0 < d) (r : ℝ) :
    clockLoss M W H sm hu ht 0 hd r = graphLoss M W ht n hd b r := by
  have hm := clock_initial M W H sm hu
  have he : clockResidual M W H n ht.le 0 = errorMap M W ht.le (averageLaw M W t n) := by
    rw [clockResidual,clock_bp_initial,← error_gap,hm]
  rw [clockLoss,clock_initial_slope,he,hm,clockDispersion,observed_zero,hm,
    graphLoss,graphDispersion,Side.full_append W M sm hu]
  rw [baseData,(Side.Iso.comm (M.network sm hu) (W.column n)).condition_eq]

end ReplicaMetric
end Visibility
