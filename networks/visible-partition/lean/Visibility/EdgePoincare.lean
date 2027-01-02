module
public import Visibility.LabelProjection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Dissipation
open NoiseFloor Function Real Astra.Binary
variable {n : ℕ} {p : Edge n → FiniteLaw Bool} {R : Fin n → Graph n → ℝ} {C : ℝ}

variable {I : Type*} [Fintype I] [DecidableEq I]
def eraseGap (F : Obs I → ℝ) (i : I) (g : Obs I) :=
  (F g - F (update g i false))^2

omit [Fintype I] in
theorem edit_le (F : Obs I → ℝ) (i : I) (g : Obs I) (a : Bool) :
    plus F i g a ≤ 2*eraseGap F i g + 2*eraseGap F i (update g i a) := by
  rw [eraseGap,eraseGap,update_idem,plus,jump]
  rcases le_total (F (update g i a)-F g) 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left h]
  linarith [sq_nonneg (F (update g i a) + F g - 2*F (update g i false))]

theorem gap_increment (P : I → FiniteLaw Bool) (F : Obs I → ℝ) (i : I) :
    inc P F i ≤ 4*(pi P).expect (eraseGap F i) := by
  apply (expect_mono (pi P) fun x => expect_mono (P i) (edit_le F i x)).trans
  simp only [expect_add,expect_const,expect_mul_left]
  change 2*(pi P).expect (eraseGap F i) + 2*(pi P).expect (average P i (eraseGap F i)) ≤ _
  rw [average_invariant]
  linarith

def gradient (F : Obs I → ℝ) (g : Obs I) := ∑ i, eraseGap F i g

theorem product_variance (P : I → FiniteLaw Bool) (F : Obs I → ℝ) :
    (pi P).covariance F F ≤ 8*(pi P).expect (gradient F) := by
  apply (variance_aux P F Finset.univ
    (fun _ _ h => congrArg F (funext fun i => h i (Finset.mem_univ _)))).trans
  unfold gradient
  rw [expect_fintype_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith [gap_increment P F i]

theorem gradient_nonneg (F : Obs I → ℝ) (g : Obs I) : 0 ≤ gradient F g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradient_sum (P : FiniteLaw (Obs I)) (F : Obs I → ℝ) :
    P.expect (gradient F) =
    ∑ g, ∑ i : I, if g i then 0 else P.weight (toggle i g) * (F (toggle i g) - F g)^2 := by
  simp only [expect,gradient,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Obs I)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (flipBit i) (fun g => P.weight g * eraseGap F i g)]
  apply Finset.sum_congr rfl
  intro g _
  change P.weight (toggle i g) * eraseGap F i (toggle i g) = _
  have ht : update g i (g i) = g := update_eq_self _ _
  cases he : g i <;> rw [he] at ht <;> simp [eraseGap,toggle,he,update_idem,ht]

end Dissipation

open Dissipation NoiseFloor Astra.Binary Real
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {n : ℕ} {d b t : ℝ}

theorem poincare (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (sm : Small (t/n) b) (F : Graph n → ℝ) :
    (M.law n t).covariance F F ≤
      (1+8*exp (2*t*b^2/d)) * (8*(M.law n t).expect (Dissipation.gradient F)) := by
  apply (M.mixture_variance hd hw sm F).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Model.law,output_expect,← expect_mul_left]
  exact expect_mono _ fun x => by
    rw [M.law_product];exact product_variance _ F

end SBM
end Visibility
