module
public import Visibility.GraphCross
public import Visibility.SignalControl
public import Visibility.Quotient

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Quadrature Listing

/-- Positive rank-one kernel used for the reference experiment. -/
structure Mother (A : Type*) [Fintype A] where
  prior : FiniteLaw A
  full : ∀ i, 0 < prior.weight i
  w : A → ℝ
  pos : ∀ i, 0 < w i

structure Hidden (A : Type*) where
  r : A → ℝ
  valid : ∀ i, active (r i)
  a : ℝ
  range : a ∈ Set.Ico (0:ℝ) 1

namespace Mother
variable {A : Type*} [Fintype A] (M : Mother A) (R : Hidden A) {n : ℕ}

def parent : SBM A where
  prior := M.prior
  full := M.full
  kernel i j := M.w i*M.w j
  positive i j := mul_pos (M.pos i) (M.pos j)
  symmetric _ _ := mul_comm _ _

def child : SBM (A × Spin) where
  prior := M.prior.bind (fun i => ternary (R.r i))
  full i := mul_pos (M.full i.1) ((R.valid i.1).pos i.2)
  kernel i j := M.w i.1*M.w j.1*signal R.a i.2 j.2
  positive i j := mul_pos (mul_pos (M.pos i.1) (M.pos j.1)) (signal_pos R.range _ _)
  symmetric i j := by rw [mul_comm (M.w i.1),signal_symm]

def mean := M.prior.expect M.w
def rate (i : A) := M.w i*M.mean

theorem mean_pos : 0 < M.mean := M.prior.expect_pos M.pos
theorem rate_pos (i : A) : 0 < M.rate i := mul_pos (M.pos i) M.mean_pos

theorem degree_parent (i : A) : M.parent.degree i = M.rate i :=
  M.prior.expect_mul_left (M.w i) M.w

theorem degree_child (i : A × Spin) : (M.child R).degree i = M.rate i.1 := by
  unfold SBM.degree
  simp only [child,expect_bind,signal,expect_mul_left,expect_sub,expect_const,
    sign_mean (R.valid _),mul_zero,sub_zero,mul_one]
  rfl

theorem degree_injective (hw : Function.Injective M.w) : Function.Injective M.parent.degree := by
  intro i j h
  rw [degree_parent,degree_parent,rate,rate] at h
  exact hw (mul_right_cancel₀ M.mean_pos.ne' h)

def labels (n : ℕ) := FiniteLaw.pi fun _ : Fin n => M.prior

theorem law_parent (g : Graph n) :
    (M.parent.law n 1).weight g = (M.labels n).expect (fun y => point (rankRate (M.w ∘ y)) g) := by
  simp only [parent,Model.law,Model.iid,FiniteLaw.output,Model.channel,Model.rate,one_mul,
    Function.comp_apply,point,labels,rankRate]

theorem law_child (g : Graph n) :
    ((M.child R).law n 1).weight g = (M.labels n).expect (fun y =>
      (pi fun i => ternary (R.r (y i))).expect (fun x =>
        point (signalRate (M.w ∘ y) R.a x) g)) := by
  change ((M.child R).iid n).expect (fun z => ((M.child R).channel 1 z).weight g) = _
  unfold Model.iid child
  rw [pi_bind]
  simp only [Model.channel,Model.rate,one_mul,labels,point,signalRate,Function.comp_apply]

end Mother
end Visibility
