module

public import Astra.FiniteLaw
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section

namespace Astra.FiniteLaw

variable {X Y : Type*} [Fintype X] [Fintype Y]

def uniform (X : Type*) [Fintype X] [Nonempty X] : FiniteLaw X where
  weight _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem expect_uniform [Nonempty X] (f : X → ℝ) :
    (uniform X).expect f = (∑ x, f x) / Fintype.card X := by
  simp only [expect, uniform, ← Finset.mul_sum, div_eq_inv_mul]

theorem expect_comp [Nonempty X] (e : Equiv.Perm X) (f : X → ℝ) :
    (uniform X).expect (fun x => f (e x)) = (uniform X).expect f := by
  rw [expect_uniform, expect_uniform, Equiv.sum_comp]

theorem expect_le_max (p : FiniteLaw X) [Nonempty X] (f : X → ℝ) :
    ∃ x, p.expect f ≤ f x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, (p.expect_mono (fun y => hx y (Finset.mem_univ y))).trans_eq (p.expect_const _)⟩

theorem swap_expect (p : FiniteLaw X) (r : FiniteLaw Y) (f : X → Y → ℝ) :
    p.expect (fun x => r.expect (f x)) = r.expect (fun y => p.expect (fun x => f x y)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (p : FiniteLaw X) (K : X → FiniteLaw Y)

/-- The observed law of a finite channel. -/
def output : FiniteLaw Y where
  weight y := p.expect (fun x => (K x).weight y)
  nonneg y := p.expect_nonneg fun x => (K x).nonneg y
  total := by
    unfold expect
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (K _).total, mul_one, p.total]

theorem output_expect (f : Y → ℝ) :
    (p.output K).expect f = p.expect (fun x => (K x).expect f) := by
  simp only [output, expect, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem joint_zero {y : Y} (h : (p.output K).weight y = 0) (x : X) :
    p.weight x * (K x).weight y = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun z => p.weight z * (K z).weight y)
    (fun z _ => mul_nonneg (p.nonneg _) ((K z).nonneg _))).mp h x (Finset.mem_univ x)

/-- At null observations use the prior, so this is always a probability law. -/
def posterior (y : Y) : FiniteLaw X where
  weight x := if (p.output K).weight y = 0 then p.weight x
    else p.weight x * (K x).weight y / (p.output K).weight y
  nonneg x := by
    split
    · exact p.nonneg x
    · exact div_nonneg (mul_nonneg (p.nonneg _) ((K x).nonneg _)) ((p.output K).nonneg _)
  total := by
    by_cases h : (p.output K).weight y = 0
    · simp only [ite_eq_left h, p.total]
    · simp only [ite_eq_right h, ← Finset.sum_div]
      exact div_self h

theorem bayes (x : X) (y : Y) :
    (p.output K).weight y * (p.posterior K y).weight x = p.weight x * (K x).weight y := by
  by_cases h : (p.output K).weight y = 0
  · rw [h, zero_mul, p.joint_zero K h]
  simp only [posterior, ite_eq_right h, mul_div_cancel₀ _ h]

/-- Disintegration includes every null observation. -/
theorem disintegrate (f : X → Y → ℝ) :
    (p.output K).expect (fun y => (p.posterior K y).expect (fun x => f x y)) =
      p.expect (fun x => (K x).expect (f x)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, bayes, mul_assoc]

theorem replica_marginal (f : X → ℝ) :
    (p.output K).expect (fun y => (p.posterior K y).expect f) = p.expect f := by
  simpa only [expect_const] using p.disintegrate K (fun x _ => f x)

theorem replica_product (f g : X → ℝ) :
    (p.output K).expect (fun y => (p.posterior K y).expect (fun x =>
      (p.posterior K y).expect (fun z => f x * g z))) =
    (p.output K).expect (fun y => (p.posterior K y).expect f * (p.posterior K y).expect g) := by
  simp only [expect_mul_left, expect_mul_right]

end Astra.FiniteLaw
