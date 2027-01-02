module
public import Visibility.Refresh

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoiseFloor
variable {x y d : ℝ} {r : ℕ}

def rest (r : ℕ) (x : ℝ) := x^r - 1 - r*(x-1)

theorem step (r : ℕ) (x : ℝ) :
    rest (r+1) x = rest r x * x + r*(x-1)^2 := by
  simp only [rest,pow_succ,Nat.cast_add,Nat.cast_one]; ring

theorem rest_nonneg (r : ℕ) (hx : 0 ≤ x) : 0 ≤ rest r x := by
  induction r with
  | zero => simp [rest]
  | succ r ih => rw [step]; positivity

theorem low (r : ℕ) (hx : 0 ≤ x) :
    ((r:ℝ)-1)*(x-1)^2 ≤ rest r x := by
  cases r with
  | zero => simp [rest]; nlinarith [sq_nonneg (x-1)]
  | succ k =>
    rw [step,Nat.cast_succ,add_sub_cancel_right]
    exact le_add_of_nonneg_left (mul_nonneg (rest_nonneg _ hx) hx)

theorem high (r : ℕ) (hx : 1 ≤ x) :
    r*((r:ℝ)-1)/2 * (x-1)^2 ≤ rest r x := by
  induction r with
  | zero => simp [rest]
  | succ k ih =>
    rw [step,Nat.cast_succ]
    have h := le_mul_of_one_le_right (rest_nonneg k (zero_le_one.trans hx)) hx
    linarith

theorem power_enough (hd : 0 < d) :
    ∃ r : ℕ, 2 ≤ r ∧ (2:ℝ) ≤ r*d^2 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/d^2)
  exact ⟨r+2,by omega,((div_lt_iff₀ (sq_pos_of_pos hd)).mp hr).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right r 2)) (sq_nonneg _))⟩

theorem balance {a c : ℝ} (hd : 0 < d) (hr : 2 ≤ r) (hk : 2 ≤ r*d^2) :
    r*a*c ≤ d*(((r:ℝ)-1)*a^2 + (r:ℝ)*((r:ℝ)-1)/2*c^2) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h : r*a*c ≤ d*((r:ℝ)/2*a^2+(r:ℝ)^2/4*c^2) := by
    apply (mul_le_mul_iff_right₀ hd).mp
    have h₁ := mul_le_mul_of_nonneg_left hk (show 0 ≤ (r:ℝ)*c^2 by positivity)
    nlinarith only [h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg (d*a-c))]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem cross_cost (hd : 0 < d) (hr : 2 ≤ r) (hk : 2 ≤ r*d^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ r*(x-1)*(y-1) + d*(rest r x + rest r y) := by
  by_cases h : 0 ≤ (x-1)*(y-1)
  · rw [mul_assoc]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h)
      (mul_nonneg hd.le (add_nonneg (rest_nonneg _ hx) (rest_nonneg _ hy)))
  have h₁ {u v : ℝ} (hu : 0 ≤ u) (hv : 1 ≤ v) :
      0 ≤ r*(u-1)*(v-1) + d*(rest r u + rest r v) := by
    have he := balance (a := 1-u) (c := v-1) hd hr hk
    rw [sub_sq_comm 1 u] at he
    have ht := mul_le_mul_of_nonneg_left (add_le_add (low r hu) (high r hv)) hd.le
    linarith
  rcases le_total 1 y with h'|h'
  · exact h₁ hx h'
  · have hx' : 1 ≤ x := by
      by_contra! hh
      exact h (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh.le) (sub_nonpos.mpr h'))
    linarith only [h₁ hy hx']

end NoiseFloor
end Visibility
