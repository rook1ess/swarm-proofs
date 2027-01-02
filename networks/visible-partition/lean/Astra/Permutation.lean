module

public import Astra.Bayes

@[expose] public section
noncomputable section
namespace Astra

open Equiv FiniteLaw

variable {L : Type*} [Fintype L] [DecidableEq L]

def qreal (L : Type*) [Fintype L] : ℝ := Fintype.card L
theorem qpos (L : Type*) [Fintype L] [Nonempty L] : 0 < qreal L := by
  unfold qreal
  positivity

/-- The centered equality kernel on labels. -/
def C (a b : L) : ℝ := (if a = b then qreal L else 0) - 1

theorem C_same (a : L) : C a a = qreal L - 1 := by simp [C]

theorem C_other {a b : L} (h : a ≠ b) : C a b = -1 := by simp [C, h]

theorem C_min (a b : L) : -1 ≤ C a b := by
  have h : 0 ≤ qreal L := Nat.cast_nonneg _
  unfold C
  split <;> linarith

theorem C_max (a b : L) : C a b ≤ qreal L - 1 := by
  have h : 0 ≤ qreal L := Nat.cast_nonneg _
  unfold C
  split <;> linarith

@[simp] theorem sum_C (a : L) : ∑ b, C a b = 0 := by
  simp [C, Finset.sum_sub_distrib, qreal]

@[simp] theorem sum_CC (a b : L) : ∑ c, C a c * C b c = qreal L * C a b := by
  calc
    _ = ∑ c, ((if b = c then C a c * qreal L else 0) - C a c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : b = c
      · rw [h, C_same, ite_eq_left rfl]
        ring
      · simp [C_other h, h]
    _ = _ := by rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq, sum_C, sub_zero, mul_comm]

variable [Nonempty L]

theorem perm_single (x : L) (f : L → ℝ) :
    (uniform (Perm L)).expect (fun π => f (π x)) = (uniform L).expect f := by
  have h (y : L) : (uniform (Perm L)).expect (fun π => f (π y)) =
      (uniform (Perm L)).expect (fun π => f (π x)) := by
    simpa only [Equiv.coe_mulRight, Perm.mul_apply, swap_apply_left] using
      expect_comp (Equiv.mulRight (swap x y)) (fun π => f (π x))
  calc
    _ = (uniform L).expect (fun y => (uniform (Perm L)).expect (fun π => f (π y))) := by
      simp only [h, expect_const]
    _ = _ := by
      rw [swap_expect (uniform L) (uniform (Perm L)) (fun y π => f (π y))]
      simp only [expect_comp, expect_const]

@[simp] theorem perm_C (a x : L) :
    (uniform (Perm L)).expect (fun π => C a (π x)) = 0 := by
  rw [perm_single x (C a), expect_uniform, sum_C, zero_div]

/-- Without-replacement covariance. In particular this holds for unbalanced
    label counts, including labelings using just one colour. -/
theorem perm_pair (a b x y : L) :
    (qreal L - 1) * (uniform (Perm L)).expect (fun π => C a (π x) * C b (π y)) =
      C a b * C x y := by
  let g := fun z : L => (uniform (Perm L)).expect (fun π => C a (π x) * C b (π z))
  have hd : g x = C a b := by
    unfold g
    rw [perm_single x (fun z => C a z * C b z), expect_uniform, sum_CC]
    exact mul_div_cancel_left₀ _ (qpos L).ne'
  change (qreal L - 1) * g y = _
  by_cases he : x = y
  · rw [← he, hd, C_same, mul_comm]
  have hu (z : L) (hz : x ≠ z) : g z = g y := by
    simpa only [g, Equiv.coe_mulRight, Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne he hz] using
      expect_comp (Equiv.mulRight (swap y z)) (fun π => C a (π x) * C b (π y))
  have hs : ∑ z, g z = 0 := by
    unfold g
    rw [← expect_fintype_sum]
    simp only [← Finset.mul_sum, Equiv.sum_comp, sum_C, mul_zero, expect_const]
  have hz : ∀ z, g z = (if x = z then C a b - g y else 0) + g y := by
    intro z
    by_cases h : x = z
    · rw [← h, hd, ite_eq_left rfl]
      ring
    · rw [ite_eq_right h, zero_add, hu z h]
  rw [Finset.sum_congr rfl (fun z _ => hz z)] at hs
  simp only [Finset.sum_add_distrib, Fintype.sum_ite_eq, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  rw [C_other he]
  unfold qreal
  linarith

end Astra
