module
public import Visibility.ComplexMean

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature

def sumSign (u : ℝ) (k : ℕ) := (1+u)^k + (1-u)^k
def diffSign (u : ℝ) (k : ℕ) := (1+u)^k - (1-u)^k

variable {u t : ℝ}

theorem stepSign (u : ℝ) (k : ℕ) :
    sumSign u (k+1) = sumSign u k + u*diffSign u k ∧
    diffSign u (k+1) = diffSign u k + u*sumSign u k := by
  simp only [sumSign,diffSign,pow_succ]
  constructor <;> ring

theorem sumSign_bound (hu : 0 ≤ u) (k : ℕ) :
    2 ≤ sumSign u k ∧ 0 ≤ diffSign u k ∧
    sumSign u k - 2 ≤ k*u*diffSign u k := by
  induction k with
  | zero => norm_num [sumSign,diffSign]
  | succ k ih =>
    rw [(stepSign u k).1,(stepSign u k).2]
    obtain ⟨hs,hd,h⟩ := ih
    have hs' : 0 ≤ sumSign u k := by linarith
    refine ⟨le_add_of_le_of_nonneg hs (mul_nonneg hu hd),by positivity,?_⟩
    push_cast
    linarith only [h,show 0 ≤ ((k:ℝ)+1)*u^2*sumSign u k by positivity]

/-- A comparison of the antisymmetric and symmetric parts, uniform in the order. -/
theorem diffSign_bound (hu : 0 ≤ u) (k : ℕ) :
    2*diffSign u k ≤ k*u*(sumSign u k+2) := by
  induction k with
  | zero => norm_num [diffSign]
  | succ k ih =>
    obtain ⟨_,hd,h⟩ := sumSign_bound hu k
    rw [(stepSign u k).1,(stepSign u k).2]
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_left h hu,
      show 0 ≤ u^2*diffSign u k by positivity]

theorem nearSign (hu : 0 ≤ u) (ht : 1/2 ≤ t) (k : ℕ) :
    (1+u)^k*(1-k*t*u) - (1-u)^k*(1+k*t*u) ≤ 2*k*(1-t)*u := by
  have hx := diffSign_bound hu k
  have hh := mul_nonneg (show 0 ≤ (k:ℝ)*u*(t-1/2) from
    mul_nonneg (by positivity) (sub_nonneg.mpr ht)) (sub_nonneg.mpr (sumSign_bound hu k).1)
  unfold sumSign diffSign at *
  linarith only [hx,hh]

theorem farSign (hu : 1 ≤ u) (ht : 1/2 ≤ t) (ht' : t ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    (1+u)^k*(1-k*t*u) + (u-1)^k*(1+k*t*u) ≤ 2*k*(1-t)*u := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hc : 1 ≤ k*t := by nlinarith
  have hc' : 0 ≤ k*t*u-1 := by nlinarith
  have hu' : 0 ≤ u-1 := sub_nonneg.mpr hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h₁ : (u-1)*(1+((j+1:ℕ):ℝ)*t*u) ≤ (1+u)*(((j+1:ℕ):ℝ)*t*u-1) := by
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ u by linarith)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hu' j)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu' (by linarith : u-1 ≤ 1+u) j)
    (mul_nonneg (show 0 ≤ 1+u by linarith) hc')
  have h₄ : 0 ≤ 2*((j+1:ℕ):ℝ)*(1-t)*u :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht')) (by linarith)
  rw [pow_succ,pow_succ (u-1)]
  linarith only [h₂,h₃,h₄]

end Quadrature
end Visibility
