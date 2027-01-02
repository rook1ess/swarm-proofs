module
public import Visibility.PulseVertexLimit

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


def windowSize (z s : ℝ) :=
  clockError (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n z s

theorem clock_burden (hs : 0 < s) (hz : s ≤ z) :
    clockBurden M W (simultaneous R) sm hu z ≤
      weightCost (Option I) L*(windowSize M W (simultaneous R) sm hu z s)^2 := by
  let G := baseData M W sm hu
  let A := MarkFlow.site (simultaneous R) n
  let P := M.iid n
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd := shared_curvature (family R) P G (hs.trans_le hz).le
  have hc : 0 ≤ curvature P G A n z :=
    curvature_nonneg P A G hn.le (hs.trans_le hz).le
  have hh : curvature P G A n z/n ≤ clockError P G A n z s ^ 2 := by
    have hv := rate_nonneg P A G hn.le hs hz
    have he := pow_le_pow_left₀ (sqrt_nonneg ((1+curvature P G A n z)/n))
      (le_add_of_nonneg_right hv) 2
    rw [sq_sqrt (by positivity)] at he
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hn.le).trans he
  apply le_trans _ (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ weightCost (Option I) L by unfold weightCost rankCost; positivity))
  rw [← mul_div_assoc,le_div_iff₀ hn,mul_comm _ (n:ℝ)]
  exact hd

omit [Nonempty L] in
theorem dispersion_le_loss (ht : 0 < t) (z : ℝ) (hd : 0 < d) (r : ℝ) :
    clockDispersion M W H sm hu z hd r ≤ clockLoss M W H sm hu ht z hd r :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

omit [Nonempty L] in
theorem loss_nonneg (ht : 0 < t) (hz : 0 ≤ z) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    0 ≤ clockLoss M W H sm hu ht z hd r :=
  (clock_dispersion_nonneg M W H sm hu hz hd hb hr).trans
    (dispersion_le_loss M W H sm hu ht z hd r)

end ReplicaMetric
end Visibility
