module
public import Visibility.SimultaneousProbes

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

open BoundedContinuousFunction

attribute [local instance] operatorTopology operatorRational operatorTower operatorComm
variable {O : Type*} [Fintype O] (A : Side X O) {c : ℝ}

variable {T : Type*} [Fintype T] (U : Side X T) {a z s t : ℝ}

theorem component_info (h : Part W V A c) :
    c*excess W U.info P ≤ excess A U.info P := by
  rw [excess,excess,h.split]
  linarith only [mul_le_mul_of_nonneg_left (U.info_mono P V.kernel) (sub_nonneg.mpr h.small)]

theorem component_gain (h : Part W V A c) : c^2*gapInfo W P ≤ gapInfo A P := by
  have h₁ := component_info P W V A W h
  have h₂ := component_info P W V A A h
  rw [gapInfo,gapInfo,sq,mul_assoc]
  apply le_trans _ h₂
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  unfold excess
  rw [interaction_symm P W A];exact h₁

theorem limited_gap : Limited (gapInfo W) :=
  Limited.difference W (F := W.info) (bound_exists _)

theorem width_deriv (a t : ℝ) :
    HasDerivAt (observed P U W a W.info) (curvature P U W a t) t :=
  second_deriv _ _ _ _ _

theorem curvature_nonneg (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ curvature P U W a t :=
  mul_nonneg ha (observed_nonneg P U W ha ht (limited_gap W) (fun Q => gap_nonneg Q W))

variable [Nonempty L] [DecidableEq L] [Nonempty I] [NeZero n] (H : I → Side L Y)
    (Q : FiniteLaw (Labels n L))

def weightCost (I L : Type*) [Fintype I] [Fintype L] :=
  rankCost L*(2*(Fintype.card I:ℝ))^2

theorem all_rank : Side.burden Q ≤ weightCost I L * gapInfo (site (allMarks H) n) Q := by
  classical
  let i := Classical.choice (inferInstance : Nonempty I)
  have he := contains_mark (uniform_weight I) (fun j => boost (H j)) i n
  have hh := component_gain Q _ _ _ he
  apply (boost_rank Q (H i)).trans
  rw [weightCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold rankCost; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [← mul_assoc,← mul_pow]
  have hn : 0 < (Fintype.card I:ℝ) := by positivity
  have hm : (2*(Fintype.card I:ℝ))*share (uniform I) i = 1 := by
    change 2*(Fintype.card I:ℝ)*((Fintype.card I:ℝ)⁻¹/2) = 1
    field_simp
  rw [hm,one_pow,one_mul]

theorem shared_curvature (G : Side (Labels n L) Z) (ht : 0 ≤ t) :
    let R := site (allMarks H) n
    n * observed Q G R n Side.burden t ≤ weightCost I L * curvature Q G R n t := by
  let R := site (allMarks H) n
  have he := observed_compare Q G R (Nat.cast_nonneg n) ht
    (limited_dependence (SBM.labelsAt n) (uniform (Fin n))) (limited_gap R)
    (C := 1) (D := weightCost I L) (fun P => by rw [one_mul]; exact all_rank H P)
  rw [one_mul] at he
  dsimp only [curvature]
  rw [mul_left_comm (weightCost I L)]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end MarkFlow
end Visibility
