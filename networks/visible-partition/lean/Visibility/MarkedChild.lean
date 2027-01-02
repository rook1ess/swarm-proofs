module
public import Visibility.PulseGain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}


theorem bp_order (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (h : Astra.Refines μ ν) (hs : 0 ≤ s) (hz : s ≤ z) :
    Astra.Refines (clockBP M W H ht hm s) (clockBP M W H ht hn z) :=
  (pulse_order W H hs (M.bp_mono ht hm hn h)).trans (pulse_time W H _ hs hz)

theorem retain_gain (ht : 0 ≤ t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (h : Astra.Refines μ ν) (hs : 0 ≤ s) (hz : s ≤ z) (hu : z ≤ U)
    (f : C(Msg L,ℝ)) (hf : Supported f) :
    gap (W.update M ht hn) (W.update M ht hm) f ≤
      exp U * gap (clockBP M W H ht hn z) (clockBP M W H ht hm s) f := by
  have hp := pulse_order_bound W H (M.updateLaw ht hm) f hf (M.bp_mono ht hm hn h) hs
  have ha := (pulse_time W H (M.updateLaw ht hn) hs hz) f hf
  have hb : exp (-s)*gap (W.update M ht hn) (W.update M ht hm) f ≤
      gap (clockBP M W H ht hn z) (clockBP M W H ht hm s) f :=
    hp.trans (sub_le_sub ha le_rfl)
  have hc := Ordered.gap_positive (W.update_mono M ht hm hn h) _ hf
  rw [← inv_mul_le_iff₀ (exp_pos _),← exp_neg]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (hz.trans hu))) hc).trans hb

universe v w

theorem marked_child (T U : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y), MomentBound W C →
    ∀ {Z : Type w} [Fintype Z] (H : Side L Z),
    ∀ {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν), Astra.Refines μ ν →
    ∀ s z : ℝ, 0 ≤ s → s ≤ z → z ≤ U →
      t * variation M μ ν ^ 2 ≤ K *
        pair (gap (clockBP M W H ht hn z) (clockBP M W H ht hm s))
          (gap ν μ) (entropyPair M) := by
  obtain ⟨K,hK,h⟩ := child_gain.{v} M T hc
  refine ⟨K*exp U,by positivity,?_⟩
  intro t ht ht' Y _ W hW Z _ H μ ν hm hn ho s z hs hz hu
  have hg := retain_gain M W H ht hm hn ho hs hz hu (probeGap M μ ν)
    (M.probe_diff_supported ho)
  rw [mul_assoc,← pair_eval]
  exact (h t ht ht' W hW hm hn ho).trans (mul_le_mul_of_nonneg_left hg hK.le)

end Ordered
end Visibility
