module
public import Visibility.SampleSplit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Real Visibility.Star
variable {X I Y A : Type*} [Fintype X] [Fintype I] [Fintype Y] [Fintype A] [DecidableEq A]
    (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X) (K : X → FiniteLaw Y)

def moveCost (Q : FiniteLaw X) :=
  p.expect fun i => distance₁ (message Q (V i)) (message P (V i))

theorem move_pos (Q : FiniteLaw X) : 0 ≤ moveCost p V P Q :=
  expect_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem move_identity (y : Y) (a : A) (v : X → A) :
    (P.output K).weight y *
      |(message (P.posterior K y) v).val a - (message P v).val a| =
      |P.covariance (indic v a) (fun x => (K x).weight y)| := by
  change (P.output K).weight y *
      |(marginal (P.posterior K y) v).weight a - (marginal P v).weight a| = _
  rw [← abs_of_nonneg ((P.output K).nonneg y),← abs_mul,mul_sub,weight,weight,obs_eval,covariance]
  apply congrArg abs
  rw [mul_comm (P.output K |>.weight y)]
  exact congrArg (· - _) (expect_congr P fun _ => mul_comm _ _)

theorem mean_shift (B : Y → ℝ) (hp : ∀ y, 0 ≤ B y) (hu : ∀ x y, (K x).weight y ≤ B y) :
    (P.output K).expect (fun y => moveCost p V P (P.posterior K y)) ≤
      (∑ y, B y) * Fintype.card A * √(defect p V P) := by
  rw [expect,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  have h (a : A) : p.expect (fun i => |P.covariance (indic (V i) a) (fun x => (K x).weight y)|)
      ≤ 1 * B y * √(defect p V P) := by
    refine mean_cov p V P zero_le_one (hp y) (g := fun _ c => if c = a then 1 else 0)
      ?_ (Z := fun x => (K x).weight y) ?_
    · intro i c; split <;> simp
    · intro x; rw [abs_of_nonneg ((K x).nonneg _)];exact hu x y
  unfold moveCost distance₁
  rw [← expect_mul_left]
  simp only [Finset.mul_sum,move_identity,expect_fintype_sum]
  apply (Finset.sum_le_sum fun a _ => h a).trans_eq
  simp; ring

end Pin
end Visibility
