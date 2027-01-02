module
public import Visibility.PredictiveSquare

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

variable [Nonempty X] (Q : FiniteLaw X)

def distance := ∑ x, |Q.weight x-P.weight x|

omit [Nonempty X] in
theorem distance_scale (c : ℝ) :
    distance P Q ≤ 2*∑ x, |Q.weight x-c*P.weight x| := by
  have he : |c-1| ≤ ∑ x, |Q.weight x-c*P.weight x| := by
    rw [abs_sub_comm]
    apply le_trans _ (Finset.abs_sum_le_sum_abs _ _)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Q.total,P.total,mul_one]
  have hh (x) : |Q.weight x-P.weight x| ≤
      |Q.weight x-c*P.weight x| + |c-1| * P.weight x := by
    apply (abs_sub_le _ (c*P.weight x) _).trans_eq
    rw [← sub_one_mul,abs_mul,abs_of_nonneg (P.nonneg x)]
  apply (Finset.sum_le_sum (s := Finset.univ) fun x _ => hh x).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,P.total,mul_one,two_mul]
  exact add_le_add le_rfl he

theorem retained_cell (y : Y) :
    floorWeight W y * distance P Q ≤
    2*((Q.output W.kernel).weight y *
      distance (P.posterior W.kernel y) (Q.posterior W.kernel y)) := by
  let o := (P.output W.kernel).weight y
  let r := (Q.output W.kernel).weight y
  have ho : 0 < o := W.output_pos P y
  have hr : 0 < r := W.output_pos Q y
  apply (mul_le_mul_of_nonneg_left (distance_scale P Q (r/o)) (floor_positive W y).le).trans
  rw [mul_left_comm,distance]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  apply (mul_le_mul_of_nonneg_right (floor_le W x y) (abs_nonneg _)).trans_eq
  rw [← abs_of_pos (W.positive x y),← abs_mul,← abs_of_pos (W.output_pos Q y),← abs_mul]
  apply congrArg abs
  rw [mul_sub ((Q.output W.kernel).weight y),FiniteLaw.bayes]
  have hx : o*(P.posterior W.kernel y).weight x = P.weight x*(W.kernel x).weight y :=
    P.bayes W.kernel x y
  change _ = Q.weight x*(W.kernel x).weight y - r*(P.posterior W.kernel y).weight x
  field_simp
  linarith only [congrArg (fun u => r*u) hx]

theorem retained_distance (h : MomentBound W C) (hc : 0 ≤ C) :
    distance P Q ≤ 2*((Fintype.card X:ℝ)*C)*
      (Q.output W.kernel).expect (fun y =>
        distance (P.posterior W.kernel y) (Q.posterior W.kernel y)) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun y _ => retained_cell P W Q y
  rw [← Finset.sum_mul,← Finset.mul_sum] at he
  have hp : 0 ≤ distance P Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hh := mul_le_mul_of_nonneg_right (common_mass W h) hp
  rw [one_mul] at hh
  apply hh.trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (Fintype.card X:ℝ)*C)).trans_eq
  rw [expect];ring

end MarkFlow
end Visibility
