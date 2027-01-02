module
public import Visibility.ProbeGrid

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin
namespace Side
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (W : Side X Y) (V : Side X Z) (P : FiniteLaw X)

def info : ℝ := price W.kernel W.base P

theorem output_pos (y : Y) : 0 < (P.output W.kernel).weight y :=
  expect_pos _ fun _ => W.positive _ _

theorem info_pos : 0 ≤ W.info P :=
  kl_nonneg (W.output_pos P) W.full

theorem split_output (p : Y × Z) :
    (P.output (W.append V).kernel).weight p =
      (P.output W.kernel).weight p.1 *
        ((P.posterior W.kernel p.1).output V.kernel).weight p.2 :=
  (path_weight P W.kernel V.kernel p.1 p.2).symm

theorem split_post (p : Y × Z) :
    P.posterior (W.append V).kernel p =
      (P.posterior W.kernel p.1).posterior V.kernel p.2 := by
  apply weights_ext
  intro x
  apply mul_left_cancel₀ ((W.append V).output_pos P p).ne'
  rw [FiniteLaw.bayes,W.split_output V P,path_joint]
  exact (mul_assoc _ _ _).symm

theorem append_info : (W.append V).info P =
    W.info P + condition W.kernel V.info P :=
  chain_equiv (Equiv.refl (Y × Z)) _ _ _ _ (fun y => (P.posterior W.kernel y).output V.kernel)
    V.base (W.split_output V P) (fun _ => rfl) (W.output_pos P) W.full
    (fun _ => V.output_pos _) V.full

theorem append_condition (F : Eval X) :
    condition (W.append V).kernel F P = condition W.kernel (condition V.kernel F) P := by
  rw [condition,expect,Fintype.sum_prod_type,condition,expect]
  apply Finset.sum_congr rfl
  intro y _
  rw [condition,expect,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [W.split_output,W.split_post,mul_assoc]

theorem info_mono {A : Type*} [Fintype A] (K : X → FiniteLaw A) :
    W.info P ≤ condition K W.info P :=
  sub_nonneg.mp (price_step W.kernel W.base P K W.positive W.full).1

theorem condition_mono {A : Type*} [Fintype A] (K : X → FiniteLaw A)
    {F G : Eval X} (h : F ≤ G) : condition K F P ≤ condition K G P :=
  expect_mono _ fun _ => h _

theorem upper_true : W.info P ≤ P.expect (fun x => Pin.KL (W.kernel x) W.base) :=
  sub_nonneg.mp (mix_bound P W.kernel W.base W.positive W.full).1

theorem info_gap : P.expect (fun x => Pin.KL (W.kernel x) W.base) - W.info P ∈
    Set.Icc (0:ℝ) (Fintype.card X) :=
  mix_bound P W.kernel W.base W.positive W.full

theorem coord_info (u : Msg X) :
    W.info (⟨u.val,u.property.1,u.property.2⟩ : FiniteLaw X) = W.cost u := by
  have he : ((⟨u.val,u.property.1,u.property.2⟩ : FiniteLaw X).output W.kernel) = W.prob u := by
    apply weights_ext
    intro y
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [info,price,he]
  rfl

end Side
end Visibility
