module
public import Visibility.SpinTruncation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real

variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {D B C : ℝ}

def effect (M : Mother A) (R : Hidden A) (g : Graph n) :=
  spinFactor R.a (M.localRates R n (degrees g)) g

theorem effect_nonneg (M : Mother A) (R : Hidden A) (g : Graph n) :
    0 ≤ M.effect R g := spin_nonneg R.range _ _

def edgeEffect (R : Hidden A) (g : Graph n) (x : Fin n → Spin) :=
  edgesProd g fun i j => signal R.a (x i) (x j)

omit [Fintype A] in
theorem edge_nonneg (R : Hidden A) (g : Graph n) (x : Fin n → Spin) :
    0 ≤ edgeEffect R g x := Finset.prod_nonneg fun _ _ => (signal_pos R.range _ _).le

theorem trimmed_upper (h : M.Large D n) (R : Hidden A) {g : Graph n}
    (hc : (count g:ℝ) ≤ C*n) :
    M.trimmed R D g ≤ exp (signalLoss D C (cutoff D)) *
      (M.prefactor (count g) (degrees g)*M.effect R g) := by
  let f (y : Labels n A) := (spins R y).expect (edgeEffect R g)
  have hf (y) : 0 ≤ f y := expect_nonneg _ (edge_nonneg R g)
  have he : M.effect R g = (M.cond (degrees g)).expect f :=
    (M.collapse_spin R (degrees g) (edgeEffect R g)).symm
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (M.base_dominates h.pos (count g) (degrees g) f hf) (exp_pos _).le)
  rw [← expect_mul_left]
  apply expect_mono
  intro y
  unfold f
  rw [← expect_mul_left,← expect_mul_left]
  apply expect_mono
  intro x
  by_cases hx : M.maxSpin D y x
  · rw [show hit (M.maxSpin D y) x = 1 by simp [hit,hx],one_mul]
    exact signal_upper h.pos h.cap (h.bounded y) R.range hc hx
  rw [show hit (M.maxSpin D y) x = 0 by simp [hit,hx],zero_mul]
  exact mul_nonneg (exp_pos _).le (mul_nonneg (div_nonneg
    (mul_nonneg (exp_pos _).le (Finset.prod_nonneg (fun _ _ =>
      pow_nonneg (M.pos _).le _))) (by positivity)) (edge_nonneg R g x))

def charge (D B C : ℝ) := exp (signalLoss D C (cutoff D)) * conversion D B

theorem charge_pos (D B C : ℝ) : 0 < charge D B C := mul_pos (exp_pos _) (exp_pos _)

theorem trimmed_comparison (h : M.Large D n) (R : Hidden A) {g : Graph n}
    (hc : (count g:ℝ) ≤ C*n) (hd : M.location (degrees g) ≤ B) :
    M.trimmed R D g ≤ (M.parent.law n 1).weight g * (charge D B C * M.effect R g) := by
  exact (trimmed_upper h R hc).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (parent_cost h hd) (M.effect_nonneg _ _))
    (exp_pos _).le).trans_eq (by unfold charge;ring))

end Mother
end Visibility
