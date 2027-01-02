module
public import Visibility.ResponseChange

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

def value (f : X → ℝ) : Eval X := fun Q => (Q.expect f)^2
def movement (f : X → ℝ) (z : Z) :=
  ((P.posterior V.kernel z).expect f - P.expect f)^2

theorem change_value (f : X → ℝ) :
    excess V (value f) P = (P.output V.kernel).expect (movement P V f) := by
  unfold excess condition value movement
  simp only [sub_sq,expect_add,expect_sub,expect_const,expect_mul_left,expect_mul_right,
    replica_marginal]
  ring

theorem drift_value (f : X → ℝ) :
    drift P W V (value f) =
    P.expect (fun x => (V.kernel x).expect (fun z => (W.kernel x).expect
      (fun y => movement (P.posterior W.kernel y) V f z))) := by
  rw [drift,condition]
  simp_rw [change_value,output_expect _ V.kernel]
  rw [P.disintegrate W.kernel (fun x y => (V.kernel x).expect
    (fun z => movement (P.posterior W.kernel y) V f z))]
  exact expect_congr _ fun _ => swap_expect _ _ _

theorem drift_sum (J : I → Eval X) :
    drift P W V (fun Q => ∑ i, J i Q) = ∑ i, drift P W V (J i) := by
  simp only [drift,condition,excess,expect_fintype_sum,← Finset.sum_sub_distrib]

theorem drift_mul (J : Eval X) (c : ℝ) :
    drift P W V (fun Q => c*J Q) = c*drift P W V J := by
  simp only [drift,condition,excess,expect_mul_left,mul_sub,expect_sub]

def energy (f : I → X → ℝ) : Eval X := fun Q => ∑ i, value (f i) Q
def cost (f : I → X → ℝ) (c : ℝ) : Eval X := fun Q => c*energy f Q

theorem drift_cost (f : I → X → ℝ) (c : ℝ) :
    drift P W V (cost f c) =
    P.expect (fun x => (V.kernel x).expect (fun z => c*(W.kernel x).expect
      (fun y => ∑ i, movement (P.posterior W.kernel y) V (f i) z))) := by
  unfold cost energy
  rw [drift_mul,drift_sum]
  simp only [drift_value,expect_fintype_sum,expect_mul_left,Finset.mul_sum]

theorem control_from_energy (f : I → X → ℝ) (c : ℝ)
    (h : ∀ Q x z, var (W.kernel x) (fun y => response Q W V y z) ≤
      c*(W.kernel x).expect (fun y => ∑ i, movement (Q.posterior W.kernel y) V (f i) z)) :
    Controls W V (cost f c) := by
  intro Q
  rw [drift_cost]
  exact expect_mono _ fun x => expect_mono _ fun z => h Q x z

end MarkFlow
end Visibility
