module
public import Visibility.MarkGain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

variable [NeZero n] [DecidableEq L] (H : Side L Y) {a : ℝ}

omit [DecidableEq L] in
theorem energy_gain (ha : 0 < a) (h : Band H a B) (f : I → Labels n L → ℝ) :
    excess (site H n) (energy f) Q ≤
      a⁻¹*H.base.expect (fun y => ∑ i, (uniform (Fin n)).expect fun j =>
        Q.covariance (fun x => intensity H y (x j)) (f i) ^ 2) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => site_gain H Q ha h (f i)
  simp only [excess,condition,energy,expect_fintype_sum,Finset.mul_sum]
  simpa only [excess,condition,Finset.sum_sub_distrib] using he

theorem excess_mul (F : Eval X) (c : ℝ) :
    excess V (fun Q => c*F Q) P = c*excess V F P := by
  rw [excess,condition,expect_mul_left,excess,condition,mul_sub]

def networkCost (t d b a B q : ℝ) := (8*(t*(2*b)/d^2))*(a⁻¹*pairConstant B q)

include hd sm hw in
theorem edge_energy (ha : 0 < a) (hB : 2*b ≤ B) (h : Band H a B) :
    excess (site H n) (energy (edgeFeature M (n := n) t)) Q ≤
      a⁻¹*((n:ℝ)^2*(pairConstant B (Fintype.card L)*Side.burden Q)) := by
  have hb' : 1 ≤ B := le_trans sm.top (by linarith [sm.hpos])
  have hv (y i) : |intensity H y i| ≤ B := by
    rw [abs_of_pos (intensity_pos H y i)]; exact (h y i).2
  have hf (i j) : |tilted M (n := n) t i j| ≤ B := by
    have e := tilted_range M hd sm hw i j
    rw [abs_of_pos (hd.trans_le e.1)];exact e.2.trans hB
  have hs (i j) : tilted M (n := n) t i j = tilted M (n := n) t j i := by
    rw [tilted,tilted,M.symmetric]
  exact (energy_gain Q H ha h _).trans (mul_le_mul_of_nonneg_left
    ((expect_mono H.base fun y => edge_probe Q hb' (hv y) hf hs).trans_eq
      (H.base.expect_const _)) (inv_nonneg.mpr ha.le))

include hd sm hw in
theorem edge_drift (ha : 0 < a) (hB : 2*b ≤ B) (h : Band H a B) :
    excess (site H n) (edgeBudget M t d b n) Q ≤
      networkCost t d b a B (Fintype.card L) * n * Side.burden Q := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht := sm.pos
  have hb := sm.hpos
  unfold edgeBudget cost
  rw [excess_mul]
  apply (mul_le_mul_of_nonneg_left (edge_energy M Q hd sm hw H ha hB h) (by positivity)).trans_eq
  unfold networkCost
  field_simp

end MarkFlow
end Visibility
