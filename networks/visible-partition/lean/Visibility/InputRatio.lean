module
public import Visibility.ControlledSandwich
public import Visibility.EdgePoincare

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

def shift (W : Side X Y) (x a : X) (y : Y) :=
  (W.kernel a).weight y / (W.kernel x).weight y

def cross (x a b : X) := (W.kernel x).expect fun y => shift W x a y * shift W x b y

omit [Fintype X] in
theorem shift_weight (x a : X) (y : Y) :
    (W.kernel x).weight y * shift W x a y = (W.kernel a).weight y :=
  mul_div_cancel₀ _ (W.positive x y).ne'

omit [Fintype X] in
theorem transport (x a : X) (f : Y → ℝ) :
    (W.kernel a).expect f = (W.kernel x).expect fun y => shift W x a y*f y := by
  simp only [expect,← mul_assoc,shift_weight]

omit [Fintype X] in
theorem shift_one (x a : X) : (W.kernel x).expect (shift W x a) = 1 := by
  simpa only [expect_const,mul_one] using (transport W x a (fun _ => 1)).symm

omit [Fintype X] in
theorem cross_one (x a : X) :
    cross W x x a = 1 ∧ cross W x a x = 1 := by
  have he (y : Y) : shift W x x y = 1 := div_self (W.positive _ _).ne'
  simp only [cross,he,one_mul,mul_one,shift_one,and_self]

omit [Fintype X] in
theorem cross_nonneg (x a : X) : 0 ≤ cross W x a a :=
  expect_nonneg _ fun _ => mul_self_nonneg _

omit [Fintype X] in
theorem shift_cov (x a b : X) :
    (W.kernel x).covariance (shift W x a) (shift W x b) = cross W x a b - 1 := by
  rw [covariance,shift_one,shift_one,mul_one];rfl

omit [Fintype X] in
theorem shift_difference (x a : X) (f : Y → ℝ) :
    (W.kernel a).expect f - (W.kernel x).expect f =
    (W.kernel x).covariance (shift W x a) f := by
  rw [covariance,shift_one,one_mul,transport W x a]

omit [Fintype X] in
theorem append_cross (x a b : X) :
    cross (W.append V) x a b = cross W x a b * cross V x a b := by
  have he (u : X) (y : Y) (z : Z) : shift (W.append V) x u (y,z) =
      shift W x u y * shift V x u z :=
    mul_div_mul_comm _ _ _ _
  unfold cross
  change ((W.kernel x).bind (fun _ => V.kernel x)).expect _ = _
  rw [expect_bind,← expect_mul_right]
  apply expect_congr
  intro y
  rw [← expect_mul_left]
  exact expect_congr _ fun z => by rw [he,he];ring

omit [Fintype X] in
theorem cross_tensor (R : Fin n → Side X Y) (x a b : X) :
    cross (Side.tensor R) x a b = ∏ i, cross (R i) x a b := by
  have he (u : X) (y : Fin n → Y) : shift (Side.tensor R) x u y =
      ∏ i, shift (R i) x u (y i) :=
    (Finset.prod_div_distrib (s := Finset.univ)
      (f := fun i => ((R i).kernel u).weight (y i))
      (g := fun i => ((R i).kernel x).weight (y i))).symm
  simp only [cross,he,← Finset.prod_mul_distrib]
  exact expect_pi_product (fun i => (R i).kernel x) (fun i y =>
    shift (R i) x a y * shift (R i) x b y)

end MarkFlow
end Visibility
