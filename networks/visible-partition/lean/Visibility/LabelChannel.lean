module
public import Visibility.SignalRetention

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

def logMovement (P Q : FiniteLaw X) :=
  Q.expect fun x => log (Q.weight x/P.weight x)^2

theorem history_relative :
    historyVariance P W V ≤ (P.output V.kernel).expect fun z =>
      logMovement (P.output W.kernel) ((P.posterior V.kernel z).output W.kernel) := by
  let f := fun z y => log
    (((P.posterior V.kernel z).output W.kernel).weight y/(P.output W.kernel).weight y)^2
  have he : historyVariance P W V ≤
      P.expect (fun x => (V.kernel x).expect fun z => (W.kernel x).expect (f z)) := by
    apply expect_mono
    intro x
    apply expect_mono
    intro z
    apply (covariance_le (W.kernel x) (fun y => response P W V y z) (V.score P z)).trans_eq
    exact expect_congr _ fun y => by rw [response_relative,joint_ratio]
  apply he.trans_eq
  unfold logMovement
  simp_rw [output_expect _ W.kernel]
  exact (P.disintegrate V.kernel (fun x z => (W.kernel x).expect (f z))).symm

theorem drift_other (f : I → X → ℝ) (c : ℝ) :
    drift P W V (cost f c) = c *
      (P.output V.kernel).expect fun z => ((P.posterior V.kernel z).output W.kernel).expect fun y =>
        ∑ i, (((P.posterior V.kernel z).posterior W.kernel y).expect (f i) -
          (P.posterior W.kernel y).expect (f i))^2 := by
  have hh (y z) :
      (P.posterior V.kernel z).posterior W.kernel y =
        (P.posterior W.kernel y).posterior V.kernel z := by
    rw [← V.split_post W P (z,y),(Side.Iso.comm V W).post]
    exact W.split_post _ _ _
  rw [drift_cost]
  simp_rw [output_expect _ W.kernel,← expect_mul_left]
  rw [P.disintegrate V.kernel
    (fun x z => (W.kernel x).expect
      (fun y => c*∑ i, (((P.posterior V.kernel z).posterior W.kernel y).expect (f i) -
          (P.posterior W.kernel y).expect (f i))^2))]
  simp only [hh,movement]

variable [DecidableEq L] (H : Side L Y) (u : X → L)

theorem along_output :
    P.output (along H u).kernel = (marginal P u).output H.kernel :=
  weights_ext fun y => (marginal_eval P u (fun a => (H.kernel a).weight y)).symm

theorem along_posterior (y : Y) :
    marginal (P.posterior (along H u).kernel y) u = (marginal P u).posterior H.kernel y := by
  apply weights_ext
  intro a
  apply mul_left_cancel₀ (H.output_pos (marginal P u) y).ne'
  rw [FiniteLaw.bayes,← along_output,Pin.weight,Pin.weight]
  simp only [expect,Finset.mul_sum,Finset.sum_mul,← mul_assoc,FiniteLaw.bayes]
  apply Finset.sum_congr rfl
  intro x _
  simp only [indic,along]
  split
  · rename_i he
    rw [he];ring
  · ring

end MarkFlow
end Visibility
