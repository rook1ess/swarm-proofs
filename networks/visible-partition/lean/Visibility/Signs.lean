module
public import Visibility.Products
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open Function Real

def fair := coin (1/2)
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem fair_mean (f : Bool → ℝ) : fair.expect f = (f true + f false) / 2 := by
  rw [fair,coin_mean (by constructor <;> norm_num)]
  ring

@[simp] theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem one_sign {a w : ℝ} (ha : 0 ≤ a) (hw : |w| ≤ 1) (x : ℝ) :
    fair.expect (fun b => exp (a * (w * sign b + x)^2)) ≤
      exp a * exp ((a + 2*a^2) * x^2) := by
  have hsq : w^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
  have he : fair.expect (fun b => exp (a * (w * sign b + x)^2)) =
      exp (a * (w^2+x^2)) * cosh (2*a*w*x) := by
    rw [fair_mean,cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add]
    simp only [sign,Bool.false_eq_true,↓reduceIte]
    ring_nf
  rw [he]
  apply (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hsq ha,
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ a^2*x^2 by positivity)]

private def coeff (N : ℝ) (m : ℕ) := 1 / (2*(N+m))

private theorem coeff_step {N : ℝ} (hN : 0 < N) (m : ℕ) :
    coeff N (m+1) + 2*(coeff N (m+1))^2 ≤ coeff N m := by
  unfold coeff
  push_cast
  have h : 0 < N + m := by positivity
  rw [← add_assoc N]
  generalize N + (m : ℝ) = z at *
  field_simp
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I]

def signs (I : Type*) [Fintype I] [DecidableEq I] := pi fun _ : I => fair

private theorem signs_aux (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1)
    {N : ℝ} (hN : 0 < N) (s : Finset I) :
    (signs I).expect (fun x => exp (coeff N s.card * (∑ i ∈ s, w i * sign (x i))^2))
      ≤ exp (s.card / (2*N)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let a := coeff N (s.card+1)
    have ha : 0 < a := by unfold a coeff; positivity
    have ha' : a ≤ 1/(2*N) := by
      unfold a coeff
      gcongr
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    let f := fun x : I → Bool => exp (a * (∑ j ∈ insert i s, w j * sign (x j))^2)
    let G := fun x : I → Bool => exp (coeff N s.card * (∑ j ∈ s, w j * sign (x j))^2)
    have hb (x) : average (fun _ : I => fair) i f x ≤ exp a * G x := by
      let u := ∑ j ∈ s, w j * sign (x j)
      have hh (b) : f (update x i b) = exp (a * (w i * sign b + u)^2) := by
        have he : (∑ j ∈ s, w j * sign (update x i b j)) = u := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
        simp only [f, Finset.sum_insert hi, update_self, he]
      unfold average
      simp only [hh]
      apply (one_sign ha.le (hw i) u).trans
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (coeff_step hN s.card) (sq_nonneg _))) (exp_pos _).le
    rw [Finset.card_insert_of_notMem hi]
    change (signs I).expect f ≤ _
    rw [signs, ← average_invariant (fun _ : I => fair) i]
    apply (expect_mono _ hb).trans
    rw [expect_mul_left]
    apply (mul_le_mul_of_nonneg_left ih (exp_pos a).le).trans
    rw [← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one,add_div]
    linarith

/-- A uniform exponential second-moment estimate by successively integrating
one sign at a time. The coefficients of the signed sum need not be equal. -/
theorem signs_bound {n : ℕ} (hn : 0 < (n : ℝ)) (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1)
    {u : ℝ} (hu : u ≤ 1/2) :
    (signs (Fin n)).expect (fun x => exp (u/(2*n) * (∑ i, w i * sign (x i))^2)) ≤ exp (1/2) := by
  have h := signs_aux w hw hn Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,show (n:ℝ)/(2*n) = 1/2 by field_simp] at h
  apply le_trans _ h
  apply expect_mono
  intro x
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold coeff
  field_simp
  nlinarith

end Visibility
