module
public import Visibility.MarkCalibration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {p : FiniteLaw I} (hp : ∀ i, 0 < p.weight i) (R : I → Side X Y)

/-- Record the sampled mark type along with its outcome. -/
def mixture : Side X (I × Y) where
  kernel x := p.bind fun i => (R i).kernel x
  base := p.bind fun i => (R i).base
  positive _ y := mul_pos (hp _) ((R y.1).positive _ _)
  full y := mul_pos (hp _) ((R y.1).full _)

theorem mixture_output :
    P.output (mixture hp R).kernel = p.bind (fun i => P.output (R i).kernel) := by
  apply weights_ext
  intro y
  exact P.expect_mul_left _ (fun x => ((R y.1).kernel x).weight y.2)

theorem mixture_post (i : I) (y : Y) :
    P.posterior (mixture hp R).kernel (i,y) = P.posterior (R i).kernel y := by
  apply weights_ext
  intro x
  apply mul_left_cancel₀ ((mixture hp R).output_pos P (i,y)).ne'
  rw [bayes,mixture_output]
  change P.weight x * (p.weight i * ((R i).kernel x).weight y) =
    p.weight i * (P.output (R i).kernel).weight y * (P.posterior (R i).kernel y).weight x
  rw [mul_assoc _ _ ((P.posterior _ _).weight x),bayes,mul_left_comm]

theorem mixture_condition (F : Eval X) :
    condition (mixture hp R).kernel F P = p.expect fun i => condition (R i).kernel F P := by
  rw [condition,mixture_output,expect_bind]
  exact expect_congr _ fun i => expect_congr _ fun y => congrArg F (mixture_post P hp R i y)

theorem mixture_info :
    (mixture hp R).info P = p.expect fun i => (R i).info P := by
  rw [Side.info,price,KL,mixture_output,expect_bind]
  apply expect_congr
  intro i
  apply expect_congr
  intro y
  exact congrArg Real.log (mul_div_mul_left (P.output (R i).kernel |>.weight y)
    ((R i).base.weight y) (hp i).ne')

theorem mixture_gain :
    condition (mixture hp R).kernel (mixture hp R).info P - (mixture hp R).info P =
    p.expect fun i => p.expect fun j =>
      condition (R i).kernel (R j).info P - (R j).info P := by
  rw [mixture_condition,mixture_info,← p.expect_const (p.expect (fun i => (R i).info P)),
    ← expect_sub]
  apply expect_congr
  intro i
  rw [expect_sub]
  congr 1
  unfold condition
  simp_rw [mixture_info]
  rw [swap_expect]

end MarkFlow
end Visibility
