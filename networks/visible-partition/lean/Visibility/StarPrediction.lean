module
public import Visibility.SampleAverage

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real
theorem exp_lip_below {x y T : ℝ} (hx : x ≤ T) (hy : y ≤ T) :
    |exp x - exp y| ≤ exp T * |x-y| := by
  have h {a c : ℝ} (ha : a ≤ T) : exp a - exp c ≤ exp T * |a-c| := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (c-a)) (exp_pos a).le
    rw [← exp_add,add_sub_cancel] at h₁
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (abs_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (a-c)) (exp_pos a).le]
  exact abs_sub_le_iff.mpr ⟨h hx,by rw [abs_sub_comm]; exact h hy⟩

namespace SBM
open Pin
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y] {n k : ℕ} [NeZero n]
    (M : SBM L) {t b : ℝ}

/-- Joint likelihood of a new root type and its ordered Poisson list of
neighbors, relative to a rate-t list with uniform independent endpoints. -/
def marked (t : ℝ) (a : L) (x : Labels n L) (z : Fin k → Fin n) :=
  M.prior.weight a * exp (-t * (empiricalMean (M.kernel a) x - 1)) *
    ∏ j, M.kernel a (x (z j))

def predicted (t : ℝ) (a : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :=
  Q.expect fun x => M.marked t a x z

def kids (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) : Children L k :=
  fun j => message Q (labelsAt n (z j))

omit [DecidableEq L] in
theorem compensator (ht : 0 ≤ t) (a : L) (x : Labels n L) :
    |exp (-t*(empiricalMean (M.kernel a) x - 1)) - exp (-t*(M.degree a-1))| ≤
      exp t * t * |empiricalMean (M.kernel a) x - M.degree a| := by
  have h : 0 < empiricalMean (M.kernel a) x := expect_pos _ fun _ => M.positive _ _
  have h₁ := mul_nonneg ht h.le
  have h₂ := mul_nonneg ht (M.degree_pos a).le
  apply (exp_lip_below (T := t) (by linarith) (by linarith)).trans_eq
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_neg,abs_of_nonneg ht,mul_assoc]

def aProd (a : L) (k n : ℕ) := fun (_ : Fin k) (_ : Fin n) => M.kernel a

def labelErr (a : L) (x : Labels n L) := |empiricalMean (M.kernel a) x - M.degree a|

def forecastErr (t : ℝ) (a : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (FiniteLaw.pi (fun _ : Fin k => uniform (Fin n))).expect fun z =>
    |M.predicted t a Q z - M.star t a (kids Q z)|

theorem forecast_point (ht : 0 ≤ t) (hu : ∀ a c, M.kernel a c ≤ b)
    (a : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    |M.predicted t a Q z - M.star t a (kids Q z)| ≤
    M.prior.weight a * exp t * t * b^k * Q.expect (M.labelErr a) +
    M.prior.weight a * exp (-t*(M.degree a-1)) *
      prodGap (labelsAt n) Q (M.aProd a k n) Finset.univ z := by
  let A := fun x : Labels n L => ∏ j, M.kernel a (x (z j))
  let c := M.prior.weight a * exp (-t*(M.degree a-1))
  have ha (x) : |A x| ≤ b^k := by
    unfold A
    rw [Finset.abs_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (show ∀ i ∈ Finset.univ, |M.kernel a (x (z i))| ≤ b from fun _ _ => by
        rw [abs_of_pos (M.positive _ _)];exact hu _ _)).trans_eq
    simp
  apply (abs_sub_le _ (c*Q.expect A) _).trans
  apply add_le_add
  · rw [predicted,← expect_mul_left,← expect_sub,← expect_mul_left]
    apply (abs_expect_sum _ _).trans
    apply expect_mono
    intro x
    change |M.prior.weight a * exp (-t*(empiricalMean (M.kernel a) x - 1)) * A x -
      c*A x| ≤ _
    unfold c
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (M.full _)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (M.compensator ht a x) (M.prior.nonneg a))
      (ha x) (abs_nonneg _) (by have := M.full a; positivity)).trans_eq
    unfold labelErr
    ring
  · have he (j : Fin k) : M.field a (kids Q z j) = Q.expect (fun x => M.kernel a (x (z j))) :=
      msg_sum Q (labelsAt n (z j)) (M.kernel a)
    simp only [star,he]
    unfold c
    rw [← mul_sub,abs_mul,abs_of_pos (mul_pos (M.full _) (exp_pos _))]
    exact le_rfl

end SBM
end Visibility
