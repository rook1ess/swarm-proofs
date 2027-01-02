module

public import Astra.Backward

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw
variable {X Y Z U : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (B : Signal X U) (R : Signal X Y) (p : FiniteLaw X)

def logVar :=
  (p.output (B.both R).send).covariance (B.changeLog R p) (B.changeLog R p)

theorem shift_logVar (c : ℝ) :
    p.after B.send (fun r => (r.output R.send).expect (fun y => (c-R.logMix r y)^2)) =
    B.logVar R p + (c-p.after B.send R.cost)^2 := by
  let q := p.output (B.both R).send
  let f := B.changeLog R p
  have he : q.expect (fun z => (c-f z)^2) =
      p.after B.send (fun r => (r.output R.send).expect (fun y => (c-R.logMix r y)^2)) := by
    unfold q f
    rw [both_expect]
    unfold after
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : (p.output B.send).weight u = 0
    · rw [h,zero_mul,zero_mul]
    · simp only [changeLog,deltaLog,B.revise_eq p u h]
  rw [← he,← mean_changeLog B R p]
  change q.expect _ = q.covariance f f + (c-q.expect f)^2
  have hh (z) : (c-f z)^2 = c^2-2*c*f z+f z*f z := by ring
  simp only [hh,expect_add,expect_sub,expect_mul_left,expect_const,covariance]
  ring

theorem upper_tail (k : ℕ) (c : ℝ) :
    (max (k*R.cost p-c) 0)^2 ≤
    (p.output (R.copies k).send).expect (fun y => (c-(R.copies k).logMix p y)^2) := by
  apply le_trans _ ((p.output (R.copies k).send).sq_expect_le_expect_sq
    (fun y => c-(R.copies k).logMix p y))
  rw [expect_sub,expect_const,sub_sq_comm]
  change _ ≤ ((R.copies k).cost p-c)^2
  rcases le_total 0 (k*R.cost p-c) with h|h
  · rw [max_eq_left h]
    exact pow_le_pow_left₀ h (sub_le_sub (R.copies_bounds p k).1 le_rfl) 2
  · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem upper_batch (k : ℕ) (c : ℝ) :
    p.after B.send (fun q => (max (k*R.cost q-c) 0)^2) ≤
      B.logVar (R.copies k) p + (c-p.after B.send (R.copies k).cost)^2 :=
  (p.after_mono _ fun r => R.upper_tail r k c).trans_eq (B.shift_logVar _ p c)

variable {R} {N : Signal X Z}

theorem lower_batch (hg : Garbled R.send N.send) {v : ℝ}
    (hv : ∀ r x, (R.send x).covariance (R.logMix r) (R.logMix r) ≤ v)
    (k : ℕ) (c : ℝ) :
    p.after (B.both (N.copies k)).send (fun q => (max (c-k*R.cost q) 0)^2) ≤
      2*(B.logVar (R.copies k) p + (c-p.after B.send (R.copies k).cost)^2) + 2*(k*v) := by
  rw [after_both]
  apply (p.after_mono _ fun r => lower_tail r hg hv k c).trans
  simp only [expect_mul_left,after_add,after_mul,after_const,shift_logVar,le_refl]

theorem mean_bracket (B : Signal X U) (hg : Garbled R.send N.send) (k : ℕ) :
    k*p.after B.send R.cost ≤ p.after B.send (R.copies k).cost ∧
    p.after B.send (R.copies k).cost ≤ k*p.after (B.both (N.copies k)).send R.cost := by
  rw [after_both,← after_mul,← after_mul]
  refine ⟨p.after_mono _ fun r => (R.copies_bounds r k).1,p.after_mono _ fun r => ?_⟩
  exact (R.copies_bounds r k).2.trans (mul_le_mul_of_nonneg_left
    (copies_garble r hg R.cost_support k) (Nat.cast_nonneg _))

end Astra.Signal
