module
public import Visibility.SignStake
public import Visibility.SparseMarks

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

variable (M : SBM L)

def penalty (r m S x y : ℝ) :=
  exp (x-S) + exp (y-S) + (S-m)^2/(2*r)

theorem penalty_pos {r : ℝ} (hr : 0 < r) (m S x y : ℝ) :
    0 ≤ penalty r m S x y := by unfold penalty; positivity

theorem penalty_lower {r m : ℝ} (hr : 0 < r) (hm : m ≤ r) (S x y : ℝ) :
    x ≤ penalty r m S x y + 3*r/2 ∧ y ≤ penalty r m S x y + 3*r/2 := by
  have hs : S-m-r/2 ≤ (S-m)^2/(2*r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (S-m-r)]
  unfold penalty
  constructor
  · linarith [Real.add_one_le_exp (x-S),Real.exp_pos (y-S)]
  · linarith [Real.add_one_le_exp (y-S),Real.exp_pos (x-S)]

def loss (ha : Allowed α f) (t r β : ℝ) (x : Score n) (z : Sample n L) (y : Bits n) :=
  penalty r (averageScore M (test ha) t n) (score M (test ha) t n z.2 y)
    (stake β x z.2 y) (stake (-β) x z.2 y)

theorem fair_ratio (ha : Allowed α f) (t : ℝ) (hβ : |β| ≤ 1/2) (x : Score n) :
    (joint M (test ha) t n).expect (fun z =>
      exp (stake β x z.1.2 z.2 - score M (test ha) t n z.1.2 z.2)) = 1 := by
  rw [observe_marks M (test ha) (fun g y => exp (stake β x g y-score M (test ha) t n g y))]
  refine Eq.trans ?_ ((M.law n t).expect_const 1)
  apply expect_congr
  intro g
  let A := (test ha).column n
  let P := M.post t g
  refine Eq.trans ?_ (fair_product hβ x g)
  change (P.output A.kernel).expect (fun y => exp (stake β x g y - A.score P y)) =
    A.base.expect (fun y => exp (stake β x g y))
  unfold expect
  apply Finset.sum_congr rfl
  intro y _
  have hp := A.output_pos P y
  have hq := A.full y
  dsimp only
  rw [exp_sub,Side.score,exp_log (div_pos hp hq)]
  field_simp

theorem loss_mean (ha : Allowed α f) (t r : ℝ) (hβ : |β| ≤ 1/2) (x : Score n) :
    let W := test ha
    (joint M W t n).expect (fun z => loss M ha t r β x z.1 z.2) =
      2 + (joint M W t n).expect (fun z =>
        (score M W t n z.1.2 z.2-averageScore M W t n)^2)/(2*r) := by
  intro W
  unfold loss penalty W
  rw [expect_add,expect_add,expect_div,fair_ratio M ha t hβ,
    fair_ratio M ha t (show |-β| ≤ 1/2 by rwa [abs_neg])]
  norm_num

end NoisyBit
end Visibility
