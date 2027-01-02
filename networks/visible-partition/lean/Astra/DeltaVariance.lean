module

public import Astra.SoftGraph

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw Direction
variable {L Y Z U : Type*} [Fintype L] [Fintype Y] [Fintype Z] [Fintype U]
  {n : ℕ} {A : Signal (Labels n L) Y} {R : Signal (Labels n L) Z}
  {N : Signal (Labels n L) U} (p : FiniteLaw (Labels n L)) {c d b v w : ℝ}

theorem delta_conditional (hr : R.Stable v d) :
    p.expect (fun x => ((A.both R).send x).covariance (A.changeLog R p)
      (A.changeLog R p)) ≤ A.sensitivity R p + v := by
  apply le_trans _ (le_of_eq (congrArg (A.sensitivity R p + ·) (p.expect_const v)))
  rw [sensitivity,← expect_add]
  apply p.expect_mono
  intro x
  rw [both_send]
  apply ((A.send x).var_prod _ _).trans
  apply add_le_add le_rfl
  exact ((A.send x).expect_mono fun y => hr.noise _ (R.log_controlled
    (A.revise p y)) x).trans_eq ((A.send x).expect_const _)

theorem variance_delta (q : FiniteLaw L) (hs : N.Soft A R c)
    (he : ((A.both N).both R).ExpRow b) (hb : 0 ≤ b)
    (hr : R.Stable v d) (hn : ∀ r, N.sensitivity R r ≤ w) :
    let P := pi fun _ : Fin n => q
    let K := A.both N
    (P.output (K.both R).send).covariance (K.changeLog R P) (K.changeLog R P) ≤
      Real.exp b*(c*P.after A.send (N.span R)+w+v) := by
  intro P K
  apply (he.variance hb q _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (delta_conditional P hr).trans
  apply add_le_add _ le_rfl
  apply (A.sensitivity_both N R P).trans
  exact add_le_add (hs P) ((P.after_mono _ hn).trans_eq (P.after_const _ _))

end Astra.Signal

namespace Astra.Sym
open FiniteLaw Direction Signal Binary
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Nontrivial L]
  [Fintype Y] [Fintype Z] (S : Sym L) {n : ℕ} [NeZero n]
  (R : Signal (Labels n L) Z)

def markVar := S.upper/S.lower^2*(6*S.upper)
omit [DecidableEq L] in
theorem markVar_pos : 0 < S.markVar := by
  have := S.lower_pos
  have := one_pos.trans_le S.upper_ge
  unfold markVar; positivity

theorem noise_sensitivity (p : FiniteLaw (Labels n L)) :
    (noisy S n).sensitivity R p ≤ S.markVar*(4*S.upper^2) := by
  apply (sensitivity_mark (noisy S n) R p S.lower_pos ((noisyLabel L).mark_limits S)).trans
  apply mul_le_mul_of_nonneg_left _ S.markVar_pos.le
  exact (sub_le_self _ ((noisy S n).cost_nonneg _)).trans
    ((p.after_mono _ fun r => (noisy S n).cost_cap r S.upper_ge S.noisy_bound).trans_eq
      (p.after_const _ _))

theorem direction_soft (D : Direction L Y) :
    (noisy S n).Soft (D.mark S n) R S.markVar :=
  soft_mark _ _ S.lower_pos (D.mark_limits S) (D.mark_garbled S n)

theorem delta_variance (A : Signal (Labels n L) Y) (D : Direction L Z) (k : ℕ)
    {b c : ℝ} (hb : 0 ≤ b) (he : A.ExpRow b)
    (hs : (noisy S n).Soft A ((D.mark S n).copies k) c) :
    let P := S.model.iid n
    let K := A.both (noisy S n)
    let J := (D.mark S n).copies k
    (P.output (K.both J).send).covariance (K.changeLog J P) (K.changeLog J P) ≤
      Real.exp (b+S.rowCost/n+k*(S.rowCost/n)) *
        (c*P.after A.send ((noisy S n).span J)+S.markVar*(4*S.upper^2)+k*(2*S.width)^2) := by
  have hh := S.rowCost_pos
  exact Signal.variance_delta S.model.prior hs
    ((he.both ((noisyLabel L).mark_row S n)).both ((D.mark_row S n).copies k))
    (by positivity) ((D.mark S n).stable_copies (D.mark_stable S) k)
    (S.noise_sensitivity _)

end Astra.Sym
