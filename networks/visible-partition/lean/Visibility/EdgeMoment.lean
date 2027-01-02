module
public import Visibility.Mixture
public import Visibility.Signs
public import Astra.Symmetric

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw

open Real

/-- A square-root factor cancels heterogeneous edge intensities in the leading
term. The exact simple-graph correction remains in the denominator. -/
theorem edge_factor {n u : ℝ} (hn : 0 < n) (hu : 0 < u) (h : u < n)
    (d x y : ℝ) :
    1 + (((u+d*√u*x)/n-u/n)*((u+d*√u*y)/n-u/n))/(u/n*(1-u/n)) =
    1 + d^2 / (n-u) * (x*y) := by
  have h1 := sub_pos.mpr h
  have h2 := sub_pos.mpr ((div_lt_one hn).mpr h)
  have he : 1-u/n = (n-u)/n := by field_simp
  rw [he]
  field_simp
  linear_combination d^2*x*y * Real.sq_sqrt hu.le

theorem correction {n u b d v : ℝ} (hn : 1 ≤ n) (hu : 0 < u)
    (hb : u ≤ b) (h : 2*b ≤ n) (hd : d^2 ≤ 1/2) (hv : |v| ≤ 1) :
    0 ≤ 1 + d^2/(n-u)*v ∧
      1 + d^2/(n-u)*v ≤ exp (d^2/n*v + 2*b/n^2) := by
  have hn' : 0 < n := by linarith
  have h1 : 0 < n-u := by linarith
  have ha : d^2/(n-u) ≤ 1 := (div_le_one h1).mpr (by linarith)
  have h2 : 0 ≤ d^2/(n-u) := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp hv).1 h2]
  have he : d^2/(n-u)-d^2/n = d^2*u/(n*(n-u)) := by field_simp; ring
  have hr : d^2*u/(n*(n-u)) ≤ 2*b/n^2 := by
    have hh : n*n/2 ≤ n*(n-u) := by nlinarith
    calc
      _ ≤ b/(n*n/2) := div_le_div₀ (hu.le.trans hb)
        (by nlinarith [mul_le_mul_of_nonneg_right hd hu.le]) (by positivity) hh
      _ = _ := by field_simp
  apply le_trans _ (add_one_le_exp _)
  have H := mul_le_mul_of_nonneg_left (abs_le.mp hv).2
    (show 0 ≤ d^2/(n-u)-d^2/n by rw [he]; positivity)
  linarith

theorem quadratic_edge_sum {n : ℕ} (x : Fin n → ℝ) :
    2 * (∑ e : Edge n, x e.val.1 * x e.val.2) ≤ (∑ i, x i)^2 := by
  have h := edge_sum (fun i j => x i * x j) (fun _ _ => mul_comm _ _)
  simp only [← Finset.mul_sum,← Finset.sum_mul] at h
  rw [sq, h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

theorem cross_bound {n : ℕ} {u : Edge n → ℝ} {b d : ℝ} (hn : 1 ≤ (n : ℝ))
    (hu : ∀ e, 0 < u e) (hb : ∀ e, u e ≤ b) (h : 2*b ≤ n) (hb0 : 0 < b)
    (hd : d^2 ≤ 1/2) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    (∏ e : Edge n, (1 + d^2/(n-u e)*(x e.val.1*x e.val.2))) ≤
      exp (2*b) * exp (d^2/(2*n) * (∑ i, x i)^2) := by
  have hn' : (0 : ℝ) < n := by linarith
  have hv (e : Edge n) : |x e.val.1*x e.val.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hx _)).trans (hx _)
  have he := fun e => correction hn (hu e) (hb e) h hd (hv e)
  apply (Finset.prod_le_prod₀ (fun e _ => (he e).1) (fun e _ => (he e).2)).trans
  rw [← exp_sum,← exp_add,exp_le_exp,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [add_comm]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (edge_count n)
      (by positivity : 0 ≤ 2*b/(n:ℝ)^2)).trans_eq
    field_simp
  · have hw := mul_le_mul_of_nonneg_left (quadratic_edge_sum x)
      (show 0 ≤ d^2/(2*n) by positivity)
    rw [← mul_assoc,show d^2/(2*n)*2 = d^2/n by field_simp] at hw
    exact hw

variable {n : ℕ}
abbrev Bits (n : ℕ) := Fin n → Bool

def perturbed (u : Edge n → ℝ) (w : Fin n → ℝ) (d : ℝ) (x : Bits n) (e : Edge n) :=
  (u e + d * √(u e) * ((w e.val.1 * sign (x e.val.1)) * (w e.val.2 * sign (x e.val.2)))) / n

def refProb (u : Edge n → ℝ) (e : Edge n) := u e / n

def coeffs (w : Fin n → ℝ) (x : Bits n) (i : Fin n) := w i ^ 2 * sign (x i)

theorem coeffs_bound {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (x : Bits n) (i : Fin n) :
    |coeffs w x i| ≤ 1 := by
  rw [coeffs,abs_mul,sign_abs,mul_one,abs_pow]
  nlinarith [abs_nonneg (w i),hw i]

theorem factor_identity {u : Edge n → ℝ} (hn : 0 < (n : ℝ)) (hu : ∀ e, 0 < u e)
    (h : ∀ e, u e < n) (d : ℝ) (w : Fin n → ℝ) (x y : Bits n) (e : Edge n) :
    let q := perturbed u w d
    let p := refProb u
    let z i := coeffs w x i * sign (y i)
    1 + (q x e-p e)*(q y e-p e)/(p e*(1-p e)) =
      1 + d^2/(n-u e)*(z e.val.1*z e.val.2) := by
  simp only [perturbed,refProb]
  rw [edge_factor hn (hu e) (h e)]
  unfold coeffs
  ring

end Visibility
