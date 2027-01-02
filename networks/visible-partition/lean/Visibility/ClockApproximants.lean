module
public import Visibility.EnvelopeControl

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


def graphLoss (ht : 0 < t) (n : ℕ) [NeZero n] (hd : 0 < d) (b r : ℝ) :=
  |graphSlope M W t n - M.H (averageLaw M W t n)| +
    (graphDispersion M W t n hd b r +
    radius (errorMap M W ht.le (averageLaw M W t n)) hd b r ^ 2)

theorem clock_approximants (hD : 0 ≤ D) (hT : 0 < T) (hU : 0 ≤ U)
    (hd : 0 < d) (hl : d < 1) (hb : 1 < b) (hr : 1 < r)
    (hs : tailRate d b r < 1) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    ∃ (S : Finset (L → ℝ)) (R : S → Side L Bool) (C : ℝ), 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t : ℝ, ∀ ht : 0 < t, t ≤ T →
      ∀ sm : Small (t/n) b, ∀ {O : Type v} [Fintype O] (W : Side L O), MomentBound W D →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
      let G := baseData M W sm (fun a i => (hw a i).2)
      let H := MarkFlow.site (simultaneous R) n
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[>] (0:ℝ),
        graphLoss M (augmented W (simultaneous R) n z p) ht n hd b r ≤
          C * clockError (M.iid n) G H n z s + ε := by
  obtain ⟨S,R,C,hc,hc'⟩ := channel_estimate.{max u v} M hT hd hl hb hr hs hw
  obtain ⟨K,hk,hk'⟩ := envelope_control.{v} M R hd hw hD hT hU hb.le
  refine ⟨S,R,C*K,mul_pos hc hk,?_⟩
  filter_upwards [hc'] with n h
  intro _ t ht ht' sm O _ W hw' z s hp hz hz' G H ε hε
  have hu (a i) := (hw a i).2
  have he := hk' n t sm ht' W hw' z s hp hz hz'
  have ha := (envelope_limit M W R sm hu (hp.trans_le hz).le).const_mul C
  have hl' : C * envelopeLimit M W R sm hu z <
      C*K*clockError (M.iid n) G H n z s + ε := by
    rw [mul_assoc C]
    exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left he hc.le) hε
  filter_upwards [ha.eventually_lt_const hl'] with p hlp
  let A := augmented W (simultaneous R) n z p
  exact (h t ht ht' sm A).trans ((mul_le_mul_of_nonneg_left
    (envelope_bound M A R sm hu) hc.le).trans hlp.le)

end ReplicaMetric
end Visibility
