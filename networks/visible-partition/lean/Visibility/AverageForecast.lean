module
public import Visibility.StarPrediction

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
    {n m : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def predictionError (t b : ℝ) (m n k : ℕ) :=
  exp t * t * b^k * (2*b/√n) + exp t * ((k:ℝ)*b^k*√((Fintype.card L:ℝ)/√m))

theorem forecast_bound (ht : 0 ≤ t) (hb : 0 ≤ b) (hu : ∀ a c, M.kernel a c ≤ b)
    (hm : 0 < m) (a : L) (k : ℕ) (K : Labels n L → FiniteLaw Y) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.forecastErr t a k) ≤
      M.prior.weight a * predictionError (L := L) t b m n k := by
  let V := labelsAt (L := L) n
  let p := uniform (Fin n)
  let D := fun Q => (FiniteLaw.pi (fun _ : Fin k => p)).expect
    (prodGap V Q (M.aProd a k n) Finset.univ)
  let α := M.prior.weight a * exp t * t * b^k
  let β := M.prior.weight a * exp (-t*(M.degree a - 1))
  have hw := M.full a
  have h (Q) : M.forecastErr (n := n) t a k Q ≤ α * Q.expect (M.labelErr a) + β * D Q := by
    apply (expect_mono _ (M.forecast_point (k := k) ht hu a Q)).trans_eq
    rw [expect_add,expect_const,expect_mul_left]
  have h₁ : (M.iid n).expect (M.labelErr a) ≤ 2*b/√n :=
    iid_fluctuation M.prior (M.kernel a) hb (fun i => by rw [abs_of_pos (M.positive _ _)]; exact hu _ _)
  have h₂ : sample p V (M.iid n) K m D ≤ (k:ℝ)*b^k*√((Fintype.card L:ℝ)/√m) := by
    apply le_trans _ (((M.iid n).output K).expect_const _).le
    apply expect_mono
    intro g
    have h' := pinned_products p V ((M.iid n).posterior K g) (M.aProd a k n) hb
      (by intro _ _ i; change |M.kernel a i| ≤ b; rw [abs_of_pos (M.positive _ _)]; exact hu _ _) m
      Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at h'
    exact h'
  apply (sample_mono p V (M.iid n) K m (F := M.forecastErr t a k)
    (G := fun Q => α * Q.expect (M.labelErr a) + β * D Q) h).trans
  rw [sample_add,sample_mul,sample_mul,sample_tower _ _ _ _ hm]
  have hβ : β ≤ M.prior.weight a * exp t := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [mul_nonneg ht (M.degree_pos a).le])) hw.le
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by unfold α; positivity))
    ((mul_le_mul_of_nonneg_left h₂ (by unfold β; positivity)).trans
    (mul_le_mul_of_nonneg_right hβ (by positivity)))).trans_eq
  unfold α predictionError
  ring

omit [DecidableEq L] in
theorem predictionError_small (t b : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, predictionError (L := L) t b m n k ≤ ε := by
  have hm := ((step_zero (Fintype.card L:ℝ)).sqrt.const_mul ((k:ℝ)*b^k)).const_mul (exp t)
  have hn := (step_zero (2*b)).const_mul (exp t*t*b^k)
  simp only [Real.sqrt_zero,mul_zero,rootStep] at hm hn
  filter_upwards [hm.eventually_lt_const (half_pos hε)] with m h₁
  filter_upwards [hn.eventually_lt_const (half_pos hε)] with n h₂
  unfold predictionError
  linarith

end SBM
end Visibility
