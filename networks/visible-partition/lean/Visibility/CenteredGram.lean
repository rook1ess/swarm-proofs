module
public import Visibility.StarProduct
public import Visibility.ReplicaBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
open Function
variable {X I A J : Type*} [Fintype X] [Fintype I] [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] (p : FiniteLaw I) (V : I → X → A) (P : FiniteLaw X)
  {b c : ℝ} {u v : I → A → ℝ} {g : J → I → A → ℝ}

def gram (p : FiniteLaw I) (U : I → X → ℝ) (x y : X) :=
  p.expect fun i => U i x * U i y

def centered (u : I → A → ℝ) (i : I) (x : X) :=
  u i (V i x) - P.expect (fun y => u i (V i y))

theorem gram_flip (U T : I → X → ℝ) (Z : X → ℝ) :
    p.expect (fun i => p.expect fun j =>
      (P.expect fun x => U i x*T j x*Z x)^2) =
    twice P (fun x y => gram p U x y*gram p T x y*(Z x*Z y)) := by
  have he (i j) : (P.expect fun x => U i x*T j x*Z x)^2 =
      P.expect (fun x => P.expect fun y =>
        (U i x*U i y)*(T j x*T j y)*(Z x*Z y)) := by
    rw [sq,← expect_mul_right]
    apply expect_congr
    intro x
    rw [← expect_mul_left]
    exact expect_congr _ fun y => by ring
  simp_rw [he]
  unfold twice
  conv_lhs => arg 2; ext i; rw [swap_expect]
  rw [swap_expect]
  apply expect_congr
  intro x
  conv_lhs => arg 2; ext i; rw [swap_expect]
  rw [swap_expect]
  apply expect_congr
  intro y
  simp only [gram,expect_mul_right,expect_mul_left]

omit [Fintype A] [DecidableEq A] in
theorem gram_sq (u : I → A → ℝ) :
    twice P (fun x y => gram p (centered V P u) x y ^ 2) =
    p.expect (fun i => p.expect fun j =>
      P.covariance (fun x => u i (V i x)) (fun x => u j (V j x)) ^ 2) := by
  have h := gram_flip p P (centered V P u) (centered V P u) (fun _ => 1)
  simpa only [mul_one,one_pow,← sq,centered,covariance_centered] using h.symm

theorem cov_sq {v w : X → A} {g h : A → ℝ}
    (hg : ∀ a, |g a| ≤ b) (hh : ∀ a, |h a| ≤ b) :
    P.covariance (fun x => g (v x)) (fun x => h (w x)) ^ 2 ≤
    b^4*(Fintype.card A:ℝ)^2 *
      ∑ d, ∑ a, P.covariance (indic v a) (indic w d)^2 := by
  let f := fun a d => P.covariance (indic v a) (indic w d)
  have hu : |P.covariance (fun x => g (v x)) (fun x => h (w x))| ≤
      b^2 * ∑ d, ∑ a, |f a d| := by
    rw [covariance_expand,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hg a) (hh d) (abs_nonneg _) ((abs_nonneg _).trans (hg a))) (abs_nonneg _)
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,mul_pow,← pow_mul] at hv
  apply hv.trans
  rw [mul_assoc (b^4)]
  exact mul_le_mul_of_nonneg_left (two_sum_bound f) (show 0 ≤ b^4 by positivity)

theorem gram_control (hu : ∀ i a, |u i a| ≤ b) :
    twice P (fun x y => gram p (centered V P u) x y ^ 2) ≤
      b^4*(Fintype.card A:ℝ)^2 * dependence p V P := by
  rw [gram_sq,dependence,← expect_mul_left]
  apply expect_mono
  intro i
  rw [← expect_mul_left]
  exact expect_mono _ fun j => cov_sq P (hu i) (hu j)

end Pin
end Visibility
