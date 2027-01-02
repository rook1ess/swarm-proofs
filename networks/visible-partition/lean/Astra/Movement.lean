module

public import Astra.ReadPay

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (N : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

def separation (r : FiniteLaw X) :=
  N.base.expect (fun y => |N.mix r y-N.mix p y|)

theorem separation_eq (r : FiniteLaw X) :
    N.separation p r = variation (r.output N.send) (p.output N.send) := by
  simp only [separation,variation,expect,output_eq,← mul_sub,abs_mul,abs_of_nonneg (N.base.nonneg _)]

theorem mean_move :
    p.after R.send (N.separation p) =
      R.base.expect (fun z => N.base.expect (fun y => |N.movement R p z y|)) := by
  rw [← R.revise_after]
  apply Finset.sum_congr rfl
  intro z _
  simp only [output_eq,separation,movement_eq,abs_mul,abs_of_pos (R.mix_pos _ _),
    expect_mul_left,mul_assoc]

theorem mean_move_bound :
    p.after R.send (N.separation p) ≤ Real.sqrt (N.displacement R p) := by
  rw [mean_move]
  have hh := (R.base.bind (fun _ => N.base)).absolute_second
    (fun z => N.movement R p z.1 z.2)
  simpa only [expect_bind,displacement] using! hh

theorem move_same (p : FiniteLaw X) :
    p.after N.send (N.separation p) ≤ Real.sqrt (N.corr p) := by
  apply (N.mean_move_bound N p).trans_eq
  have he (y z) : N.movement N p y z = N.cov p y z := by
    rw [movement_eq,cov_revise]
  simp only [displacement,he,corr_formula]

theorem separation_support : HasSupport (N.separation p) := by
  intro q
  let a y := if N.mix p y ≤ N.mix q y then (1:ℝ) else -1
  let f x := N.base.expect (fun y => a y*(N.lr x y-N.mix p y))
  have he (r : FiniteLaw X) : r.expect f =
      N.base.expect (fun y => a y*(N.mix r y-N.mix p y)) := by
    unfold f
    rw [swap_expect]
    simp only [expect_mul_left,expect_sub,expect_const,mix]
  refine ⟨f,?_,?_⟩
  · rw [he]
    apply N.base.expect_congr
    intro y
    unfold a
    split
    · rename_i h; rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    · rename_i h; rw [neg_one_mul,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  intro r
  rw [he]
  apply N.base.expect_mono
  intro y
  unfold a
  split
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

theorem move_garbled {R : Signal X Z} (h : Garbled R.send N.send) :
    p.after R.send (N.separation p) ≤ Real.sqrt (N.corr p) :=
  (p.after_garble h (N.separation_support p)).trans (N.move_same p)

end Astra.Signal
