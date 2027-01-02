module
public import Visibility.AmplitudeCost

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {D : ℝ}

def shiftCharge (M : Mother A) (D : ℝ) := 4*M.shiftSize D^2*D^2

theorem rate_eq (M : Mother A) (R : Hidden A) (x : Labels n (A × Spin)) (e : Edge n) :
    (M.child R).rate 1 x e = signal R.a (x e.val.1).2 (x e.val.2).2 *
      (M.w (x e.val.1).1 * M.w (x e.val.2).1) / n := by
  simp only [child,Model.rate,one_mul]
  rw [mul_comm]

theorem discount_controls (h : M.Large D n) (hs : M.Strong)
    (hd : M.discount D n ∈ Set.Ioc (0:ℝ) (1/2)) (hu : 4*D^2 ≤ n) (R : Hidden A) :
    Controls ((M.child (original hs R)).law n 1)
      ((M.child (reduceSignal hs D n R)).law n 1) (exp (M.shiftCharge D)) := by
  let U := original hs R
  let V := reduceSignal hs D n R
  have hi : (M.child V).iid n = (M.child U).iid n := by
    simp only [V,U,Model.iid,prior_same]
  intro f hf
  rw [← SBM.marginal,← SBM.marginal,Model.joint,Model.joint,hi]
  refine controls_bind _ _ _ _ ?_ (fun z => f z.2) (fun z => hf z.2)
  intro x
  have hp (e : Edge n) : (M.child U).rate 1 x e ≤ 1/2 :=
    (((h.window U).sparse x).range e).2.trans ((div_le_iff₀ h.pos).mpr (by linarith))
  have ht (e : Edge n) : (M.child U).rate 1 x e ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (mul_pos one_pos ((M.child U).positive _ _)) h.pos,(hp e).trans_lt (by norm_num)⟩
  apply product_controls _ _ ht ((h.window V).sparse x).coin_ok
  have h₁ (e : Edge n) :
      ((M.child V).rate 1 x e-(M.child U).rate 1 x e)^2 /
      ((M.child U).rate 1 x e*(1-(M.child U).rate 1 x e)) ≤ 4*M.discount D n^2*D^2/n := by
    have he := hp e
    rw [rate_eq] at he
    rw [rate_eq,rate_eq]
    apply local_cost h.pos (low_signal hs R _ _) (signal_gap hs R hd _ _)
      (mul_pos (M.pos _) (M.pos _)) _ he
    rw [sq]
    exact mul_le_mul (h.bound _) (h.bound _) (M.pos _).le h.cap_pos.le
  apply (Finset.sum_le_sum fun e _ => h₁ e).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn := h.pos
  apply (mul_le_mul_of_nonneg_right (edge_count n) (by positivity :
    0 ≤ 4*M.discount D n^2*D^2/n)).trans_eq
  rw [discount,shiftCharge,div_pow,sq_sqrt hn.le]
  field_simp

end Mother
end Visibility
