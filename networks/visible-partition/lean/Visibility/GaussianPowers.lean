module
public import Visibility.ComplexMean

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
variable {I : Type*} [Fintype I] {P : FiniteLaw I} {Z : I → ℝ} {N m : ℕ}

/-- The (2m)-th scalar moment, also the number of pairings. -/
def pairs : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+1)*pairs n

theorem pairs_step (m : ℕ) : pairs (m+1) = (2*(m:ℝ)+1)*pairs m := rfl

theorem pairs_pos (m : ℕ) : 0 < pairs m := by
  induction m with
  | zero => simp [pairs]
  | succ m ih => rw [pairs]; positivity

theorem evenMoment (h : NormalMoments P Z N) (hm : 2*m ≤ N) :
    P.expect (fun i => (Z i ^ 2)^m) = pairs m := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    simp only [← pow_mul] at *
    rw [Nat.mul_succ,h.succ _ (by omega),ih (by omega),pairs]
    push_cast
    rfl

theorem pair_choose (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    m.choose j * pairs j * pairs (m-j) ≤ pairs m := by
  induction m generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [pairs]
  | succ m ih =>
    cases j with
    | zero => simp [pairs]
    | succ j =>
      by_cases he : j = m
      · subst j; simp [pairs]
      have h₁ := ih (j := j) (by omega)
      have h₂ := ih (j := j+1) (by omega)
      rw [pairs_step j] at h₂
      rw [show m-j=m-(j+1)+1 by omega,pairs_step (m-(j+1))] at h₁
      have h₃ := mul_le_mul_of_nonneg_left h₁
        (by positivity : 0 ≤ 2*(j:ℝ)+1)
      have h₄ := mul_le_mul_of_nonneg_left h₂
        (by positivity : 0 ≤ 2*((m-(j+1):ℕ):ℝ)+1)
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,
        show m-j=m-(j+1)+1 by omega,pairs_step (m-(j+1)),pairs_step j,pairs_step m]
      have he' : ((m-(j+1):ℕ):ℝ) + j + 1 = (m:ℝ) := by exact_mod_cast (by omega :
        m-(j+1)+j+1=m)
      linarith only [h₃,h₄,pairs_pos m,congrArg (fun z : ℝ => z*pairs m) he']

theorem geom_partial {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), a^j) ≤ 1/(1-a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha'),← neg_sub a 1,mul_neg,geom_sum_mul]
  linarith [pow_nonneg ha (m+1)]

end Quadrature
end Visibility
