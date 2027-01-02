module
public import Visibility.ColumnDeviation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Astra.Binary
variable {L Y : Type*} [Fintype L] [Fintype Y] [DecidableEq L] (W : Side L Y)
    (M : SBM L) {t b η ε d T : ℝ} {m n : ℕ} [NeZero m] [NeZero n]

def fluctuation (t : ℝ) (m n : ℕ) [NeZero m] [NeZero n] (v : Msg L) :=
  W.observe M (n := n) t m fun Q =>
    |M.probe (SBM.emp Q) v - M.probe (W.meanLaw M t m n) v|

theorem probe_fluctuation (sm : Small (t/n) b) (se : Small η b)
    (hu : ∀ a i, M.kernel a i ≤ b) (v : Msg L)
    (he : W.columnDev (bit M se hu v) M t m n ≤ n*(η*ε)) :
    W.fluctuation M t m n v ≤ 2 * (ε +
      (M.probe ((W.append (bit M se hu v)).meanLaw M t m n) v -
       M.probe (W.meanLaw M t m n) v) + 2*η*(b+1)^2) := by
  let V := bit M se hu v
  let U := W.append V
  let r := M.probe (W.meanLaw M t m n) v
  let s := M.probe (U.meanLaw M t m n) v
  let D := U.density M t m n - W.density M t m n
  let A := fun Q : FiniteLaw (Labels n L) => M.probe (SBM.emp Q) v
  let g := fun Q => |(V.column n).info Q - n*D|
  let k := (n:ℝ)*η
  have hp : 0 < k := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) se.pos
  have hD : D ≤ η*s + 2*η^2*(b+1)^2 := (W.bit_bracket M m sm se hu v).2
  have hc : 0 ≤ s-r := sub_nonneg.mpr (M.probe_mono (W.mean_mono V M t m n) v)
  let C := k * (s-r + 2*η*(b+1)^2)
  have hC : 0 ≤ C := by unfold C; have := se.pos; positivity
  have hx (Q : FiniteLaw (Labels n L)) : k*|A Q - r| ≤
      2*g Q + 2*C - k*(A Q-r) := by
    have hq : η*A Q ≤ V.average (SBM.emp Q) := sub_nonneg.mp (bit_integral M se hu _ v).1
    have hlow := (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n)).trans (V.column_lower Q)
    have hgap : (V.column n).info Q - n*D ≤ g Q := le_abs_self _
    have hn := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) n)
    have hh : k*(A Q - r) ≤ g Q + C := by
      unfold C k
      linarith
    rw [show k*|A Q-r| = |k*(A Q-r)| by rw [abs_mul,abs_of_pos hp]]
    exact abs_le.mpr ⟨by linarith [show 0 ≤ g Q from abs_nonneg _],by linarith⟩
  have hav := W.observe_mono M t m n (F := fun Q => k*|A Q-r|)
    (G := fun Q => 2*g Q + 2*C - k*(A Q-r)) hx
  have hr : W.observe M t m A = r := (W.mean_probe M t m n v).symm
  rw [observe_scale,observe_sub,observe_add,observe_scale,observe_const,observe_scale,
    observe_sub,observe_const,hr,sub_self,mul_zero,sub_zero] at hav
  have he' : W.observe M t m g ≤ n*(η*ε) := he
  apply le_of_mul_le_mul_left _ hp
  apply hav.trans
  change _ ≤ k * (2*(ε+(s-r)+2*η*(b+1)^2))
  unfold C k
  linarith

end Side
end Visibility
