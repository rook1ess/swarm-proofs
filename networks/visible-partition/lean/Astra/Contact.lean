module

public import Astra.SmoothLimit

@[expose] public section
noncomputable section
namespace Astra
open Filter Binary
universe u

/-- Increments of a convex sequence, in units of one observation. -/
def Steps (u a : ℕ → ℝ) := Monotone a ∧ ∀ j, u (j+1)-u j = a j

theorem Steps.sandwich {u a : ℕ → ℝ} (h : Steps u a) (j k : ℕ) :
    k*a j ≤ u (j+k)-u j ∧ u (j+k)-u j ≤ k*a (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    have hm := h.1 (show j ≤ j+k by omega)
    have hu := h.1 (show j+k ≤ j+k+1 by omega)
    have hz := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) k)
    constructor <;> linarith [ih.1,ih.2,h.2 (j+k)]

/-- A discrete contact estimate. The comparison function may already include
    a penalty. Only the one-sided increment bound is used here. -/
theorem contact_steps {u a v b : ℕ → ℝ} (ha : Steps u a) (hb : Steps v b)
    {j : ℕ} (hj : 0 < j) {e L : ℝ} (he : 0 ≤ e) (hl : 0 ≤ L)
    (h : ∀ i, u i - v i ≤ u j - v j + e)
    (hc : ∀ i k : ℕ, b (i+k) - b i ≤ k*L) {k : ℕ} (hk : 0 < k) :
    a (j+k) - a j ≤ k*(6*L + 3*e) := by
  have h₁ : b (j-1) - a j ≤ e := by
    have hu := ha.2 (j-1)
    have hv := hb.2 (j-1)
    rw [Nat.sub_add_cancel hj] at hu hv
    linarith [h (j-1),ha.1 (Nat.sub_le j 1)]
  have h₂ : b (j+(k+k)) - a j ≤ (2*k+1 : ℕ)*L + e := by
    have hh := hc (j-1) (2*k+1)
    rw [show j-1+(2*k+1) = j+(k+k) by omega] at hh
    exact (sub_le_iff_le_add'.mpr (by linarith))
  have h₃ : (k:ℝ) * (a (j+k) - a j) ≤
      k * (2*((2*k+1 : ℕ)*L+e)) + e := by
    have h' := (ha.sandwich (j+k) k).1
    rw [Nat.add_assoc] at h'
    have h'' := (hb.sandwich j (k+k)).2
    rw [Nat.cast_add] at h''
    linarith [h (j+(k+k)),(ha.sandwich j k).1,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := zero_lt_one.trans_le hk'
  apply le_of_mul_le_mul_left _ hp
  apply h₃.trans
  push_cast
  have hl' := mul_le_mul_of_nonneg_right hk' hl
  have he' := mul_le_mul_of_nonneg_right hk' he
  linarith [mul_le_mul_of_nonneg_left hl' hp.le,mul_le_mul_of_nonneg_left he' hp.le,
    mul_le_mul_of_nonneg_left he hp.le]

end Astra
