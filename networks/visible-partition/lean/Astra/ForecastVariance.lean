module

public import Astra.Forecast

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw
variable {X Y Z U : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (B : Signal X U) (p : FiniteLaw X) {R : Signal X Y} {N : Signal X Z}

theorem two_sided (hg : Garbled R.send N.send) {v : ℝ}
    (hv : ∀ r x, (R.send x).covariance (R.logMix r) (R.logMix r) ≤ v)
    (k : ℕ) :
    let A := B.both (N.copies k)
    let J := R.copies k
    let c := k*p.after A.send R.cost
    p.after A.send (fun q => (k*R.cost q-c)^2) ≤
      A.logVar J p + 2*B.logVar J p + 2*(k*v) +
      3*(k*(p.after (A.both (N.copies k)).send R.cost-p.after B.send R.cost))^2 := by
  intro A J c
  let w := k*(p.after (A.both (N.copies k)).send R.cost-p.after B.send R.cost)
  have hb := mean_bracket p B hg k
  have ha := mean_bracket p A hg k
  have he : (c-p.after B.send J.cost)^2 ≤ w^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr hb.2)
    unfold w
    rw [mul_sub]
    exact sub_le_sub (ha.1.trans ha.2) hb.1
  have hf : (c-p.after A.send J.cost)^2 ≤ w^2 := by
    rw [sub_sq_comm]
    apply pow_le_pow_left₀ (sub_nonneg.mpr ha.1)
    unfold w
    rw [mul_sub]
    exact sub_le_sub ha.2 (hb.1.trans hb.2)
  have hs (q : FiniteLaw X) : (k*R.cost q-c)^2 =
      (max (k*R.cost q-c) 0)^2+(max (c-k*R.cost q) 0)^2 := by
    rcases le_total (k*R.cost q) c with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),sub_sq_comm]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
  simp_rw [hs,after_add]
  apply (add_le_add (A.upper_batch R p k c) (B.lower_batch p hg hv k c)).trans
  change _ ≤ A.logVar J p + 2*B.logVar J p + 2*(k*v) + 3*w^2
  unfold J at *
  linarith only [he,hf]

theorem direction_change (hg : Garbled R.send N.send) (k : ℕ) :
    p.after (B.both (N.copies k)).send R.cost - p.after B.send R.cost ≤
      B.future p N k - p.after B.send N.cost := by
  rw [future,after_both,after_both,← after_sub,← after_sub]
  apply p.after_mono
  intro q
  rw [gain_swap,gain_swap q (N.copies k)]
  exact sub_le_sub (q.after_garble hg (N.copies k).cost_support) le_rfl

theorem forecast_variance (hg : Garbled R.send N.send) {v : ℝ}
    (hv : ∀ r x, (R.send x).covariance (R.logMix r) (R.logMix r) ≤ v)
    (k : ℕ) :
    let A := B.both (N.copies k)
    let J := R.copies k
    (k : ℝ)^2*A.incrementVar R p ≤
      A.logVar J p + 2*B.logVar J p + 2*(k*v) +
      3*(k*(B.future p N (k+k)-B.future p N 0))^2 := by
  intro A J
  have h := B.two_sided p hg hv k
  dsimp only at h
  simp only [← mul_sub,mul_pow,after_mul] at h
  apply (show (k:ℝ)^2*A.incrementVar R p ≤ _ from h).trans
  apply add_le_add le_rfl
  rw [future_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he (F : FiniteLaw X → ℝ) :
      p.after (A.both (N.copies k)).send F = p.after (B.both (N.copies (k+k))).send F := by
    simp only [A,after_both,copies_add]
  rw [he,← mul_pow]
  apply pow_le_pow_left₀
  · apply mul_nonneg (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (B.after_gain _ p R)
  exact mul_le_mul_of_nonneg_left (B.direction_change p hg (k+k)) (Nat.cast_nonneg _)

end Astra.Signal
