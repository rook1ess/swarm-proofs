module
public import Visibility.PinCostChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Grow
variable {n : ℕ} {t : ℝ}

theorem old_gap (n : ℕ) (t : ℝ) : t - oldDensity n t = t/(n+1) := by
  rw [oldDensity]
  field_simp
  ring

theorem old_lt (ht : 0 < t) (n : ℕ) : oldDensity n t < t :=
  sub_pos.mp ((old_gap n t).symm ▸ (show 0 < t/(n+1) by positivity))

theorem old_pos (ht : 0 < t) (hn : 0 < (n:ℝ)) : 0 < oldDensity n t := by
  unfold oldDensity
  positivity

theorem old_tendsto (t : ℝ) : Tendsto (fun n => oldDensity n t) atTop (𝓝 t) := by
  have h := (tendsto_natCast_atTop_atTop.const_div_atTop t).comp (tendsto_add_atTop_nat 1)
  have h' := tendsto_const_nhds (x := t) |>.sub h
  rw [sub_zero] at h'
  convert h' using 1
  funext n
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  linarith [old_gap n t]

end Grow

namespace SBM
open Pin Grow GraphKL Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {n m : ℕ} [NeZero n] (M : SBM L) {t b d s : ℝ}

theorem pin_tangent (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hm : 0 < m) (hs : 0 < s) (hst : s < t) :
    (t-s)*n*(M.pinnedH s m n - slopeCost (L := L) d b t m n) ≤
      M.pinCost t m n - M.pinCost s m n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs' := div_pos hs hn
  have hst' := div_lt_div_of_pos_right hst hn
  let p := uniform (Fin n)
  let V := labelsAt (L := L) n
  let P := M.iid n
  let N := (Fintype.card (Edge n):ℝ)
  let e := t/n * edgeCost d b
  let D := fun r Q => divergence Q (M.weights n) (r/n)
  let I := pinnedInfo P p V m (M.weights n) (s/n)
  have h := pins_mono p V P m
    (F := fun Q => (t/n-s/n)*(prediction Q (M.weights n) (s/n) - N*e))
    (G := fun Q => D t Q - D s Q)
    (fun Q => (GraphKL.sandwich Q hd sm (M.edge_box hw) hs' hst').1)
  rw [pins_mul,pins_sub,pins_const _ _ _ _ hm,pins_sub,pins_prediction,← sub_div] at h
  rw [M.pinCost_divergence sm,M.pinCost_divergence (sm.reduce hs' hst'.le)]
  apply le_trans _ h
  have he : N*e/(n:ℝ)^2 ≤ e := by
    rw [div_le_iff₀ (by positivity),mul_comm e]
    exact mul_le_mul_of_nonneg_right (edge_count n) (mul_pos sm.pos (cost_pos hd sm.hpos)).le
  have hi : M.pinnedH s m n - samplingCost (L := L) b d m n ≤ I / (n:ℝ)^2 := by
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp
      (abs_sub_le_iff.mp (M.empirical_prediction (n := n) hd sm.top hw hm s)).2)
  calc
    _ ≤ (t-s)*n*(I/(n:ℝ)^2 - N*e/(n:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos (sub_pos.mpr hst) hn).le
      rw [slopeCost,← sub_sub]
      exact sub_le_sub hi he
    _ = (t-s)/n*(I-N*e) := by field_simp

end SBM
end Visibility
