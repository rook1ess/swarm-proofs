module
public import Visibility.GroupsTwin
public import Visibility.DrawSites
public import Visibility.FieldScore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Twin
open Pin Real
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem centered_exp (p : FiniteLaw X) {f : X → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ x, |f x| ≤ B) (h₀ : p.expect f = 0) (u : ℝ) :
    p.expect (fun x => exp (u*f x)) ≤ exp (u^2*B^2/2) := by
  have h (x : X) : exp (u*f x) ≤ cosh (u*B)+f x*(sinh (u*B)/B) := by
    have ht : |f x/B| ≤ 1 := by
      rw [abs_div,abs_of_pos hB]
      exact (div_le_one hB).mpr (hf x)
    have he := exp_mul_le_cosh_add_mul_sinh ht (u*B)
    rw [show f x/B*(u*B) = u*f x by field_simp] at he
    exact he.trans_eq (by ring)
  apply (p.expect_mono h).trans
  rw [expect_add,expect_const,expect_mul_right,h₀,zero_mul,add_zero]
  exact (cosh_le_exp_half_sq _).trans_eq (by ring_nf)

/-- A bounded centered step, seen by the exponential of a square. -/
theorem square_step (p : FiniteLaw X) {f : X → ℝ} {B D : ℝ} (hB : 0 < B)
    (hf : ∀ x, |f x| ≤ B) (h₀ : p.expect f = 0) (hD : 2*B^2 < D) (s : ℝ) :
    p.expect (fun x => exp ((s+f x)^2/D)) ≤ exp (s^2/(D-2*B^2)+B^2/D) := by
  have hp : 0 < D := (by positivity : 0 ≤ 2*B^2).trans_lt hD
  have hq : 0 < D-2*B^2 := sub_pos.mpr hD
  have h (x : X) : exp ((s+f x)^2/D) ≤ exp (s^2/D+B^2/D)*exp (2*s/D*f x) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have he : f x^2 ≤ B^2 := sq_le_sq' (neg_le_of_abs_le (hf x)) (le_of_abs_le (hf x))
    have := div_le_div_of_nonneg_right he hp.le
    have hh : (s+f x)^2/D = s^2/D+f x^2/D+2*s/D*f x := by ring
    linarith
  apply (p.expect_mono h).trans
  rw [expect_mul_left]
  apply (mul_le_mul_of_nonneg_left (centered_exp p hB hf h₀ _) (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_le_exp.mpr
  have he : s^2/D+(2*s/D)^2*B^2/2 ≤ s^2/(D-2*B^2) := by
    have hm : (D+2*B^2)/D^2 ≤ 1/(D-2*B^2) := by
      rw [div_le_div_iff₀ (by positivity) hq]
      nlinarith [sq_nonneg (B^2)]
    calc
      _ = s^2*((D+2*B^2)/D^2) := by field_simp
      _ ≤ s^2*(1/(D-2*B^2)) := mul_le_mul_of_nonneg_left hm (sq_nonneg s)
      _ = _ := by ring
  linarith

/-- The sum of independent bounded centered terms has a Gaussian tail. -/
theorem square_moment (p : FiniteLaw X) {f : X → ℝ} {B : ℝ} (hB : 0 < B)
    (hf : ∀ x, |f x| ≤ B) (h₀ : p.expect f = 0) {k : ℕ} (hk : 0 < k) :
    (FiniteLaw.pi (fun _ : Fin k => p)).expect
      (fun z => exp ((∑ j, f (z j))^2/(4*B^2*k))) ≤ 2 := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have h (j : ℕ) (hj : j ≤ k) (s : ℝ) :
      (FiniteLaw.pi (fun _ : Fin j => p)).expect
        (fun z => exp ((s+∑ i, f (z i))^2/(4*B^2*k))) ≤
      exp (s^2/(4*B^2*k-2*B^2*j)+j*(B^2/(2*B^2*k))) := by
    induction j generalizing s with
    | zero => simp
    | succ j ih =>
      have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      rw [expect_cons]
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [swap_expect]
      have hd : 2*B^2 < 4*B^2*k-2*B^2*j := by nlinarith [sq_pos_of_pos hB]
      have he (x : X) : (FiniteLaw.pi (fun _ : Fin j => p)).expect
          (fun z => exp ((s+(f x+∑ i, f (z i)))^2/(4*B^2*k))) ≤
          exp ((s+f x)^2/(4*B^2*k-2*B^2*j))*exp (j*(B^2/(2*B^2*k))) := by
        rw [← exp_add]
        simpa only [add_assoc] using ih (by omega) (s+f x)
      apply (p.expect_mono he).trans
      rw [expect_mul_right]
      apply (mul_le_mul_of_nonneg_right (square_step p hB hf h₀ hd s) (exp_pos _).le).trans
      rw [← exp_add]
      apply exp_le_exp.mpr
      have hm : B^2/(4*B^2*k-2*B^2*j) ≤ B^2/(2*B^2*k) := by
        apply div_le_div_of_nonneg_left (sq_nonneg B) (by positivity)
        nlinarith [sq_pos_of_pos hB]
      push_cast
      rw [show 4*B^2*k-2*B^2*((j:ℝ)+1) = 4*B^2*k-2*B^2*j-2*B^2 by ring]
      linarith
  have hh := h k le_rfl 0
  simp only [zero_add] at hh
  apply hh.trans
  have hv : (0:ℝ)^2/(4*B^2*k-2*B^2*k)+k*(B^2/(2*B^2*k)) = 1/2 := by field_simp; ring
  rw [hv]
  have h₁ := add_one_le_exp (-(1/2):ℝ)
  have h₂ : exp (-(1/2):ℝ)*exp (1/2) = 1 := by rw [← exp_add]; norm_num
  nlinarith [exp_pos (1/2:ℝ)]

variable (W W' : Side X Y) (P Q : FiniteLaw X)

/-- An estimator computed from common data compares the two posterior means.
The reference posterior is only controlled through the relative entropy. -/
theorem estimator_gap (S S' : X → ℝ) (e : Y → ℝ) {r A : ℝ} (hr : 0 < r)
    (h : ∀ x, (W.kernel x).expect (fun y => exp (r*(S x-e y)^2)) ≤ A)
    (h' : ∀ x, (W'.kernel x).expect (fun y => exp (r*(S' x-e y)^2)) ≤ A) :
    twin W.kernel W'.kernel (fun P Q => (P.expect S-Q.expect S')^2) P Q ≤
      2/r*(cost W.kernel W'.kernel P Q+2*A) := by
  have hj (R : FiniteLaw X) (f : X → ℝ) (c : ℝ) :
      exp (r*(R.expect f-c)^2) ≤ R.expect fun x => exp (r*(f x-c)^2) := by
    apply le_trans _ (Visibility.NoiseFloor.mean_exp R fun x => r*(f x-c)^2)
    apply exp_le_exp.mpr
    rw [expect_mul_left]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have := R.sq_expect_le_expect_sq fun x => f x-c
    rwa [expect_sub,expect_const] at this
  have h₁ : (P.output W.kernel).expect
      (fun y => r*((P.posterior W.kernel y).expect S-e y)^2) ≤ A := by
    have hs (y : Y) : r*((P.posterior W.kernel y).expect S-e y)^2 ≤
        (P.posterior W.kernel y).expect fun x => exp (r*(S x-e y)^2) :=
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)).trans (hj _ _ _)
    apply (expect_mono _ hs).trans
    rw [P.disintegrate W.kernel fun x y => exp (r*(S x-e y)^2)]
    exact (P.expect_mono h).trans_eq (expect_const _ _)
  have h₂ : (P.output W.kernel).expect
      (fun y => r*((Q.posterior W'.kernel y).expect S'-e y)^2) ≤
      cost W.kernel W'.kernel P Q+A := by
    have hv := variational_kl (W.output_pos P) (W'.output_pos Q)
      (fun y => r*((Q.posterior W'.kernel y).expect S'-e y)^2)
    have hm : (Q.output W'.kernel).expect
        (fun y => exp (r*((Q.posterior W'.kernel y).expect S'-e y)^2)) ≤ A := by
      apply (expect_mono _ fun y => hj _ _ _).trans
      rw [Q.disintegrate W'.kernel fun x y => exp (r*(S' x-e y)^2)]
      exact (Q.expect_mono h').trans_eq (expect_const _ _)
    unfold cost
    linarith
  have hs : twin W.kernel W'.kernel (fun P Q => (P.expect S-Q.expect S')^2) P Q ≤
      2/r*((P.output W.kernel).expect (fun y => r*((P.posterior W.kernel y).expect S-e y)^2)+
        (P.output W.kernel).expect (fun y => r*((Q.posterior W'.kernel y).expect S'-e y)^2)) := by
    rw [← expect_add,← expect_mul_left]
    refine expect_mono _ fun y => ?_
    rw [← mul_add,← mul_assoc,div_mul_cancel₀ _ hr.ne']
    nlinarith [sq_nonneg ((P.posterior W.kernel y).expect S-e y+
      ((Q.posterior W'.kernel y).expect S'-e y))]
  exact hs.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Twin
end Visibility
