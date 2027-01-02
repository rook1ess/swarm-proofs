module
public import Visibility.ProbeEnvelope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable {I : Type*} [Fintype I] (R : I → Side L Bool) {s z : ℝ}
    (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)


variable {T U D : ℝ} (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
universe v

def envelopeCost (I L : Type*) [Fintype I] [Fintype L] :=
  √(1+MarkFlow.scale L^2 * weightCost (Option I) L)

theorem envelope_cost_pos (I L : Type*) [Fintype I] [Fintype L] : 0 < envelopeCost I L := by
  unfold envelopeCost weightCost rankCost
  positivity

theorem envelope_add {x y A B C u w : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (h : x ≤ A*u) (g : y ≤ C*w) :
    x+B*y ≤ (A+B*C)*(u+w) := by
  linarith only [h,mul_le_mul_of_nonneg_left g hb,mul_nonneg ha hw,
    mul_nonneg (mul_nonneg hb hc) hu]

include hd hw in
theorem envelope_control (hD : 0 ≤ D) (ht : 0 < T) (hu : 0 ≤ U) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℝ) (sm : Small (t/n) b), t ≤ T →
      ∀ {A : Type v} [Fintype A] (S : Side L A), MomentBound S D →
      ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ U →
      let upper := fun a j => (hw a j).2
      let G := baseData M S sm upper
      let H := MarkFlow.site (simultaneous R) n
      envelopeLimit M S R sm upper z ≤ C * clockError (M.iid n) G H n z s := by
  obtain ⟨C,hC,h⟩ := simultaneous_probes M hd hw (family R) hD ht hu hb
  have he := envelope_cost_pos I L
  refine ⟨envelopeCost I L+(1+(Fintype.card I:ℝ))*C,by positivity,?_⟩
  intro n _ t sm ht' A _ S hS z s hs hz hz' upper G H
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hp := (hs.trans_le hz).le
  have hc := curvature_nonneg (M.iid n) H G hn hp
  have hg := shared_curvature (family R) (M.iid n) G hp
  exact envelope_add he.le (by positivity) hC.le (sqrt_nonneg _)
    (rate_nonneg (M.iid n) H G hn hs hz)
    (scale_sqrt hn (sq_nonneg (MarkFlow.scale L))
      (by unfold weightCost rankCost; positivity) hc hg)
    (h n t sm ht' S hS z s hs hz hz')

end ReplicaMetric
end Visibility
