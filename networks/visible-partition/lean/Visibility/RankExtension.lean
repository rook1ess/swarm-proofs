module
public import Visibility.LoopDecision
public import Visibility.SplitModel
public import Visibility.EffectiveModel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted

structure Extension {A L : Type*} [Fintype A] [Fintype L]
    (P : Mother A) (M : SBM L) (π : L → A) : Prop where
  push : ∀ f : A → ℝ, M.prior.expect (fun i => f (π i)) = P.prior.expect f
  row : ∀ (i : L) (f : A → ℝ),
    M.prior.expect (fun j => M.kernel i j*f (π j)) =
      P.w (π i)*P.prior.expect (fun a => P.w a*f a)

variable {A L C : Type*} [Fintype A] [Fintype L] [Fintype C] {P : Mother A}
    {M : SBM L} {π : L → A} {t : ℝ}

theorem parent_extension (P : Mother A) : Extension P P.parent id := by
  refine ⟨fun _ => rfl,fun i f => ?_⟩
  simp only [Mother.parent,id_eq,mul_assoc,expect_mul_left]

theorem child_extension (P : Mother A) (R : Hidden A) :
    Extension P (P.child R) Prod.fst := by
  refine ⟨fun f => ?_,fun i f => ?_⟩
  · simp only [Mother.child,expect_bind,expect_const]
  simp only [Mother.child,expect_bind,Quadrature.signal,expect_mul_right,expect_mul_left,
    expect_sub,expect_const,Quadrature.sign_mean (R.valid _),mul_zero,sub_zero,mul_one]
  rw [← expect_mul_left]
  exact expect_congr _ fun j => mul_assoc _ _ _

theorem Extension.degree (h : Extension P M π) (i : L) :
    M.degree i = P.rate (π i) := by
  have hh := h.row i (fun _ => 1)
  simp only [mul_one] at hh
  exact hh

theorem Extension.mark (h : Extension P M π) (w : ℕ → ℝ) (i : L) :
    DegreeTest.rowMean M w i = poissonAverage w (P.rate (π i)) := by
  rw [DegreeTest.rowMean,h.degree]

variable [DecidableEq C] (σ : Grouping L C)

theorem sum_by_class (u : L → ℝ) (g : C → ℝ) :
    ∑ i, u i*g (σ.val i) =
      ∑ a, (∑ i, if σ.val i = a then u i else 0)*g a := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem prior_class (M : SBM L) (g : C → ℝ) :
    M.prior.expect (fun i => g (σ.val i)) = (M.coarsePrior σ).expect g :=
  sum_by_class σ M.prior.weight g

theorem row_class (M : SBM L) (i : L) (g : C → ℝ) :
    M.prior.expect (fun j => M.kernel i j*g (σ.val j)) = ∑ a, M.row σ i a * g a := by
  simp only [expect,← mul_assoc]
  rw [sum_by_class σ (fun j => M.prior.weight j * M.kernel i j) g]
  simp only [SBM.row,SBM.part,ite_mul,zero_mul]

end Weighted
end Visibility
