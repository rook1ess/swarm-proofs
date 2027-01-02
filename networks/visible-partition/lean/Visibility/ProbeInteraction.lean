module
public import Visibility.UniformSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

omit [Fintype X] in
theorem entropy_sum (p q : FiniteLaw Y) (hq : ∀ y, 0 < q.weight y) :
    KL p q = ∑ y, q.weight y * Λ (p.weight y/q.weight y) := by
  have he (y) : q.weight y * Λ (p.weight y/q.weight y) =
      p.weight y*log (p.weight y/q.weight y) - p.weight y + q.weight y := by
    rw [Λ,mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ (hq y).ne',mul_one]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,p.total,q.total,sub_add_cancel]
  rfl

def joint (y : Y) (z : Z) := (P.output (W.append V).kernel).weight (y,z)
def separate (y : Y) (z : Z) := (P.output W.kernel).weight y * (P.output V.kernel).weight z
def contribution (y : Y) (z : Z) :=
  separate P W V y z * Λ (joint P W V y z/separate P W V y z)

theorem interaction :
    condition W.kernel V.info P - V.info P = ∑ y, ∑ z, contribution P W V y z := by
  let q := fun y => (P.posterior W.kernel y).output V.kernel
  have he : (P.output W.kernel).output q = P.output V.kernel :=
    weights_ext fun z => P.replica_marginal W.kernel (fun x => (V.kernel x).weight z)
  have h := mix_increment (P.output W.kernel) q V.base (fun _ => V.output_pos _) V.full
  rw [he] at h
  apply h.trans
  rw [expect]
  apply Finset.sum_congr rfl
  intro y _
  rw [entropy_sum _ _ (V.output_pos P),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [contribution,separate,joint,W.split_output]
  dsimp only [q]
  rw [mul_div_mul_left _ _ (W.output_pos P y).ne',mul_assoc]

theorem difference (y : Y) (z : Z) :
    joint P W V y z - separate P W V y z =
      P.covariance (fun x => (W.kernel x).weight y) (fun x => (V.kernel x).weight z) := rfl

theorem interaction_symm :
    condition W.kernel V.info P - V.info P = condition V.kernel W.info P - W.info P := by
  have he := (Side.Iso.comm W V).info_eq P
  rw [Side.append_info,Side.append_info] at he
  linarith only [he]

end MarkFlow
end Visibility
