module
public import Visibility.PriceConcentration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Pin
namespace Side
variable {X Y A I : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype I]
    (W : Side X Y) (P : FiniteLaw X)

theorem change_log (Q : FiniteLaw X) :
    (Q.output W.kernel).expect (fun y => |W.score Q y - W.score P y|) ≤
      W.info Q - (Q.output W.kernel).expect (W.score P) + 2 := by
  let p := P.output W.kernel
  let q := Q.output W.kernel
  have h (y) : q.weight y * |W.score Q y - W.score P y| ≤
      q.weight y * (W.score Q y - W.score P y) + 2 * p.weight y := by
    have hp : 0 < p.weight y := W.output_pos _ _
    have hq : 0 < q.weight y := W.output_pos _ _
    have he : W.score Q y - W.score P y = log (q.weight y / p.weight y) := by
      change log (q.weight y/W.base.weight y) - log (p.weight y/W.base.weight y) = _
      rw [log_div hq.ne' (W.full y).ne',log_div hp.ne' (W.full y).ne',
        log_div hq.ne' hp.ne']
      ring
    have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hq hp)) hq.le
    rw [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ hq.ne'] at hl
    rw [he]
    rcases le_total 0 (log (q.weight y / p.weight y)) with hh|hh
    · rw [abs_of_nonneg hh]; linarith
    · rw [abs_of_nonpos hh]; linarith
  have hl := Finset.sum_le_sum (s := Finset.univ) fun y _ => h y
  rw [Finset.sum_add_distrib,← Finset.mul_sum,p.total,mul_one] at hl
  rw [← W.score_mean Q,← expect_sub]
  exact hl

theorem spread_shift (Q : FiniteLaw X) (c : ℝ) :
    W.deviation Q c ≤ W.info Q - (Q.output W.kernel).expect (W.score P) + 2 +
      (Q.output W.kernel).expect (fun y => |W.score P y-W.info P|) + |W.info P-c| := by
  have hh (y) : |W.score Q y-c| ≤ |W.score Q y - W.score P y| +
      |W.score P y-W.info P| + |W.info P-c| :=
    (abs_sub_le _ (W.info P) _).trans (add_le_add (abs_sub_le _ (W.score P y) _) le_rfl)
  apply (expect_mono _ hh).trans
  rw [expect_add,expect_const,expect_add]
  exact add_le_add (add_le_add (W.change_log P Q) le_rfl) le_rfl

variable [DecidableEq A] (p : FiniteLaw I) (V : I → X → A)

def pinned (m : ℕ) := randomPins p V m W.info P

def spread (m : ℕ) := randomPins p V m (fun Q => W.deviation Q (W.pinned P p V m)) P

theorem spread_bound {m : ℕ} (hm : 0 < m) :
    W.spread P p V m ≤ W.dispersion P + 2 * m * Fintype.card A + 2 := by
  let c := W.pinned P p V m
  have h := pins_mono p V P m (F := fun Q => W.deviation Q c)
    (G := fun Q => W.info Q - (Q.output W.kernel).expect (W.score P) + 2 +
      (Q.output W.kernel).expect (fun y => |W.score P y-W.info P|) + |W.info P-c|)
    (fun Q => W.spread_shift P Q c)
  apply h.trans
  simp only [pins_add,pins_sub,pins_const _ _ _ _ hm,output_expect,pins_tower _ _ _ hm]
  have hc : c - W.info P ∈ Set.Icc (0:ℝ) (m*Fintype.card A) :=
    Pin.cost _ _ P p V W.positive W.full hm
  have he : P.expect (fun x => (W.kernel x).expect (W.score P)) = W.info P :=
    (P.output_expect W.kernel _).symm.trans (W.score_mean P)
  rw [he,abs_sub_comm (W.info P),abs_of_nonneg hc.1,← output_expect]
  change c - W.info P + 2 + W.dispersion P + _ ≤ _
  linarith [hc.2]

end Side
end Visibility
