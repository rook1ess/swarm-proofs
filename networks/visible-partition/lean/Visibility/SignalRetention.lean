module
public import Visibility.PosteriorRetention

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

omit [Nonempty X] in
theorem distance_square :
    distanceSq P Q ≤ distance P Q ^ 2 ∧
    distance P Q ^ 2 ≤ (Fintype.card X:ℝ) * distanceSq P Q := by
  constructor
  · rw [sq]
    conv_rhs => lhs;unfold distance
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun a => |Q.weight a-P.weight a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ x)) (abs_nonneg _)
  · exact abs_sum_bound _

def retention (q C : ℝ) := (2*(q*C))^2*q
def historyFactor (q C : ℝ) := 4*(q^2*C)*retention q C

theorem retained_square (h : MomentBound W C) (hc : 0 ≤ C) :
    distanceSq P Q ≤ retention (Fintype.card X) C *
      (Q.output W.kernel).expect (fun y =>
        distanceSq (P.posterior W.kernel y) (Q.posterior W.kernel y)) := by
  have hd : 0 ≤ distance P Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (distance_square P Q).1.trans
  apply (pow_le_pow_left₀ hd (retained_distance P W Q h hc) 2).trans
  rw [mul_pow,retention,mul_assoc,← expect_mul_left]
  exact mul_le_mul_of_nonneg_left ((sq_expect_le_expect_sq _ _).trans
    (expect_mono _ fun _ => (distance_square _ _).2)) (sq_nonneg _)

theorem retained_log (h : MomentBound W C) (hc : 0 ≤ C) :
    (Q.output W.kernel).expect (fun y =>
      log ((Q.output W.kernel).weight y/(P.output W.kernel).weight y)^2) ≤
    historyFactor (Fintype.card X) C *
      (Q.output W.kernel).expect (fun y =>
        distanceSq (P.posterior W.kernel y) (Q.posterior W.kernel y)) := by
  rw [historyFactor,mul_assoc (4*_)]
  exact (predictive_square P W Q h).trans
    (mul_le_mul_of_nonneg_left (retained_square P W Q h hc) (by positivity))

end MarkFlow
end Visibility
