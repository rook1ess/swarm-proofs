module
public import Visibility.SquareList

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def quadraticCost (t : ℝ) (a : L) (Q : FiniteLaw (Labels n L)) :=
  t^2 * Q.expect (fun x => M.labelErr a x ^ 2) +
  (Fintype.card L:ℝ)^2 * dependence (uniform (Fin n)) (labelsAt n) Q

theorem square_products (hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    (positions n k).expect (fun z =>
      prodGap (labelsAt n) Q (M.aProd a k n) Finset.univ z ^ 2) ≤
    (4*b^2)^k * ((Fintype.card L:ℝ)^2 * dependence (uniform (Fin n)) (labelsAt n) Q) := by
  have h (j i c) : |M.aProd a k n j i c| ≤ b := (abs_of_pos (M.positive a c)).le.trans (hu a c)
  have hv := product_square (uniform (Fin n)) (labelsAt n) Q hb h Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hv
  exact hv

theorem prediction_square (ht : 0 ≤ t) (hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    (positions n k).expect (fun z => (M.predicted t a Q z - M.star t a (kids Q z))^2) ≤
      2*(M.prior.weight a*exp t)^2*(4*b^2)^k*M.quadraticCost t a Q := by
  let c := M.prior.weight a*exp t
  let β := M.prior.weight a*exp (-t*(M.degree a-1))
  let G := prodGap (labelsAt n) Q (M.aProd a k n) Finset.univ
  have h (z : Fin k → Fin n) : (M.predicted t a Q z - M.star t a (kids Q z))^2 ≤
      2*(c*t*b^k*Q.expect (M.labelErr a))^2 + 2*β^2*(G z)^2 := by
    apply (square_add (M.forecast_point ht hu a Q z)).trans_eq
    change 2*(c*t*b^k*Q.expect (M.labelErr a))^2 + 2*(β*G z)^2 = _
    ring
  have hβ : β ≤ c := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [mul_nonneg ht (M.degree_pos a).le])) (M.prior.nonneg a)
  have hβ' : 0 ≤ β := mul_nonneg (M.prior.nonneg a) (exp_pos _).le
  apply (expect_mono _ h).trans
  rw [expect_add,expect_const,expect_mul_left]
  have h₁ : (b^k)^2 ≤ (4*b^2)^k := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg b]) _
  have h₂ := Q.sq_expect_le_expect_sq (M.labelErr a)
  have h₃ : 0 ≤ Q.expect (fun x => M.labelErr a x ^ 2) :=
    expect_nonneg Q fun _ => sq_nonneg _
  have h₄ : (positions n k).expect (fun z => G z ^ 2) ≤ _ := M.square_products hb hu a k Q
  rw [quadraticCost,mul_add (2*_ * _)]
  apply add_le_add
  · have hv := mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)) (show 0 ≤ 2*c^2*t^2 by positivity)
    unfold c at hv ⊢
    linarith only [hv]
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ' hβ 2) two_pos.le)
      h₄ (expect_nonneg _ fun _ => sq_nonneg _) (by positivity)).trans_eq ?_
    unfold c; ring

def squareGap (t : ℝ) (a : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (positions n k).expect fun z => (M.listed t a Q z - M.star t a (kids Q z))^2

theorem joint_square (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    M.squareGap t a k Q ≤
      4*(M.prior.weight a*exp t)^2*(4*b^2)^k*(listScale t b/n+M.quadraticCost t a Q) := by
  have ht : 0 ≤ t := by
    simpa using ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos).le
  have hh (z : Fin k → Fin n) :
      (M.listed t a Q z - M.star t a (kids Q z))^2 ≤
      2*(M.listed t a Q z-M.predicted t a Q z)^2 +
      2*(M.predicted t a Q z-M.star t a (kids Q z))^2 := by
    linarith only [sq_nonneg (M.listed t a Q z + M.star t a (kids Q z)-2*M.predicted t a Q z)]
  apply (expect_mono _ hh).trans
  rw [expect_add,expect_mul_left,expect_mul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (M.listed_square sm hu a k Q) two_pos.le)
    (mul_le_mul_of_nonneg_left (M.prediction_square ht sm.hpos.le hu a k Q) two_pos.le)).trans_eq
    (by ring)

end SBM
end Visibility
