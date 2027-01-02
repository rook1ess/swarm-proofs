module
public import Visibility.RankControl

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature Real
variable {n : ℕ} {D a C K : ℝ} {w : Fin n → ℝ} {x : Fin n → Spin} {g : Graph n}

def signalLoss (D C K : ℝ) := D^2/2+K+C*(2*D^2)

theorem used_upper (hn : 0 < (n:ℝ)) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) D)
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hc : (count g:ℝ) ≤ C*n) (x : Fin n → Spin) :
    ∑ e ∈ used g, signalRate w a x e ≤ C*(2*D^2) := by
  apply (Finset.sum_le_sum fun e _ => (signal_cap hw ha x e).2).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*D^2/n by positivity)).trans_eq
    (by field_simp)

theorem signal_upper (hn : 0 < (n:ℝ)) (hu : 2*D^2 ≤ n)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) D) (ha : a ∈ Set.Ico (0:ℝ) 1)
    (hc : (count g:ℝ) ≤ C*n) (hk : massRate (marked w x) ≤ K) :
    point (signalRate w a x) g ≤ exp (signalLoss D C K) *
      (baseTerm w (count g) (degrees g)*edgesProd g (fun i j => signal a (x i) (x j))) := by
  have hp (e) : signalRate w a x e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(signal_cap hw ha x e).1,(signal_cap hw ha x e).2.trans ((div_le_one hn).mpr hu)⟩
  have h₁ := absent_upper (fun e => (hp e).2) g
  rw [signal_sum] at h₁
  have h₂ := mul_le_of_le_one_left (mass_nonneg (marked w x)) ha.2.le
  have h₃ : absent g (signalRate w a x) ≤ exp (signalLoss D C K - massRate w) := by
    apply h₁.trans
    apply exp_le_exp.mpr
    unfold signalLoss
    linarith only [hk,h₂,diag_upper hw hn,mul_nonneg ha.1 (diag_nonneg (marked w x)),
      used_upper hn hw ha hc x]
  rw [point_eq hp]
  apply (mul_le_mul_of_nonneg_left h₃ (Finset.prod_nonneg (fun e _ => (hp e).1))).trans_eq
  rw [signal_prod,sub_eq_add_neg,Real.exp_add,baseTerm]
  ring

end Listing
end Visibility
