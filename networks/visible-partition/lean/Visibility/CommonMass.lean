module
public import Visibility.GraphWindow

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

def floorWeight (y : Y) := (∑ a, ((W.kernel a).weight y)⁻¹)⁻¹

theorem floor_positive (y : Y) : 0 < floorWeight W y :=
  inv_pos.mpr (Finset.sum_pos (fun _ _ => inv_pos.mpr (W.positive _ _)) Finset.univ_nonempty)

omit [Nonempty X] in
theorem floor_le (a : X) (y : Y) : floorWeight W y ≤ (W.kernel a).weight y := by
  apply le_trans _ (inv_inv ((W.kernel a).weight y)).le
  exact (inv_anti₀ (inv_pos.mpr (W.positive a y)) (Finset.single_le_sum
    (f := fun b => ((W.kernel b).weight y)⁻¹)
    (fun _ _ => (inv_pos.mpr (W.positive _ _)).le) (Finset.mem_univ a)))

omit [Nonempty X] in
theorem floor_lower (y : Y) : floorWeight W y ≤ (P.output W.kernel).weight y :=
  (P.expect_const _).symm.le.trans (P.expect_mono fun a => floor_le W a y)

omit [Nonempty X] in
theorem weighted_moment (h : MomentBound W C) (x : X) :
    ∑ y, (W.kernel x).weight y ^ 2/floorWeight W y ≤ (Fintype.card X:ℝ)*C := by
  have he (y) : (W.kernel x).weight y ^ 2/floorWeight W y =
      ∑ a, (W.kernel a).weight y*(shift W a x y*shift W a x y) := by
    rw [floorWeight,div_inv_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_assoc,shift_weight,shift,div_eq_mul_inv,sq,mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (s := Finset.univ) fun a _ => h a x).trans_eq (by simp)

theorem common_mass (h : MomentBound W C) :
    1 ≤ (∑ y, floorWeight W y)*((Fintype.card X:ℝ)*C) := by
  let a := Classical.choice (inferInstance : Nonempty X)
  let f := fun y => √(floorWeight W y)
  let g := fun y => (W.kernel a).weight y/f y
  have hp (y) : 0 < f y := sqrt_pos.mpr (floor_positive W y)
  have he (y) : f y*g y = (W.kernel a).weight y := mul_div_cancel₀ _ (hp y).ne'
  have hf (y) : f y ^ 2 = floorWeight W y := sq_sqrt (floor_positive W y).le
  have hg (y) : g y ^ 2 = (W.kernel a).weight y ^ 2/floorWeight W y := by unfold g; rw [div_pow,hf]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp only [he,hf,hg,FiniteLaw.total,one_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (weighted_moment W h a)
    (Finset.sum_nonneg fun y _ => (floor_positive W y).le))

end MarkFlow
end Visibility
