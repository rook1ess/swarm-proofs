module

public import Astra.Selection

@[expose] public section
noncomputable section
namespace Astra
open Finset

theorem pois_step (t : ℝ) (k : ℕ) : ((k+1:ℕ):ℝ)*pois t (k+1) = t*pois t k := by
  simp only [pois,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (0:ℝ) < k+1 := by positivity
  field_simp

def splitSum (t r : ℝ) (f : ℕ → ℝ) (k : ℕ) :=
  ∑ p ∈ antidiagonal k, pois t p.1 * f p.1 * pois r p.2

theorem split_rec (t r : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * splitSum t r f (k+1) =
      t*splitSum t r (fun i => f (i+1)) k + r*splitSum t r f k := by
  unfold splitSum
  rw [mul_sum]
  let g (p : ℕ × ℕ) := pois t p.1 * f p.1 * pois r p.2
  have he (p : ℕ × ℕ) (hp : p ∈ antidiagonal (k+1)) :
      ((k+1 : ℕ) : ℝ) * g p = p.1 * g p + p.2 * g p := by
    rw [← mem_antidiagonal.mp hp,Nat.cast_add,add_mul]
  rw [sum_congr rfl he,sum_add_distrib,Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero,zero_mul,zero_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro p _
    unfold g
    rw [← mul_assoc,← mul_assoc,pois_step]; ring
  · apply sum_congr rfl
    intro p _
    unfold g
    rw [mul_left_comm,pois_step]; ring

theorem split_coeff {A : Type*} (t M : ℝ) (F G : A → ℕ → ℝ) (U : A → A)
    (h₀ : ∀ a, G a 0 = F a 0)
    (hf : ∀ a i, F a (i+1) = F (U a) i)
    (hg : ∀ a i, M*G a (i+1) = t*G (U a) i + (M-t)*G a i)
    (a : A) (k : ℕ) :
    pois M k * G a k = splitSum t (M-t) (F a) k := by
  induction k generalizing a with
  | zero =>
    simp only [splitSum,show antidiagonal (0:ℕ) = {(0,0)} by ext p; simp,
      sum_singleton,h₀,pois,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    rw [mul_right_comm,← Real.exp_add,show -t + -(M-t) = -M by ring]
  | succ k ih =>
    apply mul_left_cancel₀ (show ((k+1:ℕ):ℝ) ≠ 0 by positivity)
    rw [← mul_assoc,pois_step,mul_comm M,mul_assoc,hg,split_rec]
    simp only [hf,← ih]
    ring

theorem poisson_split {A : Type*} (t M : ℝ) (F G : A → ℕ → ℝ) (U : A → A)
    (h₀ : ∀ a, G a 0 = F a 0)
    (hf : ∀ a i, F a (i+1) = F (U a) i)
    (hg : ∀ a i, M*G a (i+1) = t*G (U a) i + (M-t)*G a i)
    (a : A) {x y : ℝ} (hx : HasSum (fun i => pois t i * F a i) x)
    (hy : HasSum (fun i => pois M i * G a i) y) : x = y := by
  have hz := pois_total (M-t)
  have h := hx.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hz.summable
    (summable_mul_of_summable_norm hx.summable.norm hz.summable.norm)
  rw [hx.tsum_eq,hz.tsum_eq,mul_one] at h
  rw [h,← hy.tsum_eq]
  exact tsum_congr fun k => (split_coeff t M F G U h₀ hf hg _ _).symm

end Astra
