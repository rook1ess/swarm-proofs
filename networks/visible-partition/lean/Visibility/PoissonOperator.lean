module
public import Visibility.ExperimentOperator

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

def read (f : Test X) : Operator X →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (⟨P⟩ : Point X)).comp
    ((act W).comp (ContinuousLinearMap.apply ℝ (Test X) f))

theorem read_apply (f : Test X) (U : Operator X) :
    read P W f U = condition W.kernel (unpack (U f)) P := rfl

theorem read_power (f : Test X) (k : ℕ) :
    read P W f (act V ^ k) = values P W V (unpack f) k := by
  rw [← act_power,read_apply,values,program,Side.append_condition];rfl

local instance operatorTopology : IsTopologicalRing (Operator X) :=
  NonUnitalSeminormedRing.toIsTopologicalRing (α := Operator X)

local instance operatorRational : NormedAlgebra ℚ (Operator X) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Operator X)

local instance operatorTower : IsScalarTower ℝ (Operator X) (Operator X) :=
  ⟨fun _ _ _ => rfl⟩

local instance operatorComm : SMulCommClass ℝ (Operator X) (Operator X) :=
  ⟨fun a f g => ContinuousLinearMap.ext fun x => (map_smul f a (g x)).symm⟩

def flow (t : ℝ) : Operator X := exp (-t) • NormedSpace.exp (t • act V)

theorem exp_kernel (t : ℝ) :
    HasSum (fun k : ℕ => (t^k/(k.factorial:ℝ)) • (act V ^ k))
      (NormedSpace.exp (t • act V)) := by
  have he := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • act V)
  simp only [NormedSpace.expSeries_apply_eq,smul_pow,smul_smul,← div_eq_inv_mul] at he
  exact he

theorem observed_read (f : Test X) (a z : ℝ) :
    observed P W V a (unpack f) z = read P W f (flow V (a*z)) := by
  have he := (exp_kernel V (a*z)).map (read P W f) (read P W f).continuous
  simp only [Function.comp_def,map_smul,smul_eq_mul,read_power] at he
  rw [observed,poissonAverage,expGenerating,he.tsum_eq,flow,map_smul,smul_eq_mul]

theorem observed_condition (f : Test X) (a z : ℝ) :
    observed P W V a (unpack f) z = condition W.kernel (unpack (flow V (a*z) f)) P := by
  rw [observed_read,read_apply]

theorem flow_identity : flow W 0 = 1 := by
  rw [flow,neg_zero,Real.exp_zero,one_smul,zero_smul,NormedSpace.exp_zero]

theorem flow_add (s t : ℝ) : flow W (s+t) = flow W s * flow W t := by
  have hc := ((Commute.refl (act W)).smul_left s).smul_right t
  have he : NormedSpace.exp (s • act W + t • act W) =
      NormedSpace.exp (s • act W) * NormedSpace.exp (t • act W) :=
    NormedSpace.exp_add_of_commute (𝔸 := Operator X) hc
  rw [flow,flow,flow,neg_add,Real.exp_add,add_smul,he,
    smul_mul_assoc,mul_smul_comm,smul_smul]

theorem act_flow (t : ℝ) : Commute (act W) (flow V t) :=
  ((act_commute W V).smul_right t).exp_right.smul_right _

theorem flow_commute (s t : ℝ) : Commute (flow W s) (flow V t) :=
  ((act_flow W V t).smul_left s).exp_left.smul_left _

end MarkFlow
end Visibility
