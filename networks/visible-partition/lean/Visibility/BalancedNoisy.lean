module
public import Visibility.ProbeInteraction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

def scale (L : Type*) [Fintype L] := ((Fintype.card L:ℝ)+1)⁻¹
theorem scale_pos (L : Type*) [Fintype L] : 0 < scale L := by unfold scale;positivity

variable [Nonempty L] [DecidableEq L] (u v : X → L)

def noisy : Side L L where
  kernel a :=
    { weight := fun b => scale L*(1+if a=b then 1 else 0)
      nonneg := by
        intro b
        have := scale_pos L
        split <;> positivity
      total := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]
        simp [scale,inv_mul_cancel₀ (by positivity : (Fintype.card L:ℝ)+1 ≠ 0)] }
  base := uniform L
  positive := by
    intro a b
    change 0 < scale L*(1+if a=b then 1 else 0)
    have := scale_pos L
    split <;> positivity
  full := by intro a; change 0 < (Fintype.card L:ℝ)⁻¹;positivity

def along (H : Side L Y) (u : X → L) : Side X Y where
  kernel x := H.kernel (u x)
  base := H.base
  positive _ _ := H.positive _ _
  full _ := H.full _

omit [Fintype X] in
theorem noisy_range (x : X) (a : L) :
    ((along noisy u).kernel x).weight a ∈ Set.Icc (scale L) (2*scale L) := by
  change scale L*(1+if u x=a then 1 else 0) ∈ _
  have := scale_pos L
  split <;> constructor <;> linarith

theorem noisy_expected (a : L) :
    (P.output (along noisy u).kernel).weight a ∈ Set.Icc (scale L) (2*scale L) :=
  ⟨(P.expect_const _).symm.le.trans (P.expect_mono fun x => (noisy_range u x a).1),
    (P.expect_mono fun x => (noisy_range u x a).2).trans_eq (P.expect_const _)⟩

theorem noisy_difference (a b : L) :
    joint P (along noisy u) (along noisy v) a b -
      separate P (along noisy u) (along noisy v) a b =
    (scale L)^2 * P.covariance (indic u a) (indic v b) := by
  rw [difference]
  change P.covariance (fun x => scale L*(1+indic u a x)) (fun x => scale L*(1+indic v b x)) = _
  simp only [covariance,mul_mul_mul_comm (scale L) _ (scale L),add_mul,mul_add,
    mul_one,expect_add,expect_const,expect_mul_left,expect_mul_right]
  ring

end MarkFlow
end Visibility
