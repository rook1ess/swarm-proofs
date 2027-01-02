module
public import Visibility.PoissonOperator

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

def SplitAt (c : ℝ) : Prop :=
  ∀ (P : FiniteLaw X) (F : Eval X),
    condition A.kernel F P =
      c*condition W.kernel F P + (1-c)*condition V.kernel F P

theorem split_linear (h : SplitAt W V A c) :
    act A = c • act W + (1-c) • act V := by
  apply ContinuousLinearMap.ext
  intro f
  ext q
  exact h q.law (unpack f)

theorem flow_split (h : SplitAt W V A c) (t : ℝ) :
    flow A t = flow W (t*c) * flow V (t*(1-c)) := by
  have hh := ((act_commute W V).smul_left (t*c)).smul_right (t*(1-c))
  have he : NormedSpace.exp ((t*c) • act W + (t*(1-c)) • act V) =
      NormedSpace.exp ((t*c) • act W) * NormedSpace.exp ((t*(1-c)) • act V) :=
    NormedSpace.exp_add_of_commute (𝔸 := Operator X) hh
  rw [flow,flow,flow,split_linear W V A h,smul_add,smul_smul,smul_smul,he,
    smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,
    show -(t*c)+ -(t*(1-c)) = -t by ring]

theorem shifted_condition (f : Test X) (a z : ℝ) :
    observed P W V a (unpack f) z = unpack ((act W * flow V (a*z)) f) P :=
  observed_condition P W V f a z

theorem axis_split (h : SplitAt W V A c) (s t : ℝ) :
    flow A t * flow W s = flow W (t*c+s) * flow V (t*(1-c)) := by
  rw [flow_split W V A h,mul_assoc,(flow_commute V W _ _).eq,
    ← mul_assoc,← flow_add]

theorem two_axes (h : SplitAt W V A c) (a z s : ℝ) :
    flow A (a*z) * flow W (a*(s*c)) * flow V (a*(s*(1-c))) = flow A (a*(z+s)) := by
  rw [mul_assoc (flow A _),← mul_assoc a s c,← mul_assoc a s (1-c),
    ← flow_split W V A h,← flow_add,← mul_add]

end MarkFlow
end Visibility
