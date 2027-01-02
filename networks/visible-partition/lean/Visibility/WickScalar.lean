module
public import Visibility.ComplexMean

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Complex
variable {I : Type*} [Fintype I] {P : FiniteLaw I} {Z : I → ℝ} {N : ℕ}

def hermiteTest (k : ℕ) (z : ℂ) := z^(k+1) - k*z^(k-1)

theorem test_step (k : ℕ) (z : ℂ) :
    hermiteTest k z * z = hermiteTest (k+1) z + z^k := by
  cases k with
  | zero => simp [hermiteTest,sq]
  | succ k =>
    simp only [hermiteTest,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

theorem NormalMoments.vanish (h : NormalMoments P Z N) {k : ℕ} (hk : k ≤ N) :
    avg P (fun i => hermiteTest k (Z i)) = 0 := by
  cases k with
  | zero =>
    simp only [hermiteTest,Nat.zero_add,pow_one,Nat.cast_zero,zero_mul,sub_zero,avg_real,h.mean,ofReal_zero]
  | succ k =>
    have he := congrArg Complex.ofReal (h.succ k hk)
    simp only [ofReal_mul,ofReal_add,ofReal_natCast,ofReal_one] at he
    simp only [hermiteTest,Nat.succ_sub_one,Nat.cast_succ,avg_sub,avg_mul,
      ← ofReal_pow,avg_real]
    exact sub_eq_zero.mpr he

def Integration (P : FiniteLaw I) (Z : I → ℝ) (N : ℕ) (f g : I → ℂ) :=
  ∀ k, k ≤ N → avg P (fun i => hermiteTest k (Z i) * f i) =
    avg P (fun i => (Z i:ℂ)^k * g i)

theorem Integration.affine {f g : I → ℂ} (h : Integration P Z (N+1) f g) (a b : ℂ) :
    Integration P Z N (fun i => (a*Z i+b)*f i)
      (fun i => a*f i + (a*Z i+b)*g i) := by
  intro k hk
  have hl (i) : hermiteTest k (Z i) * ((a*Z i+b)*f i) =
      a*(hermiteTest (k+1) (Z i)*f i) + b*(hermiteTest k (Z i)*f i) + a*((Z i:ℂ)^k*f i) := by
    linear_combination (a*f i) * test_step k (Z i)
  simp only [hl,avg_add,avg_mul,h k (by omega),h (k+1) (by omega)]
  rw [← avg_mul,← avg_mul,← avg_add,← avg_mul,← avg_add]
  exact avg_congr _ fun _ => by ring

variable {J : Type*} [DecidableEq J]

def affineProd (s : Finset J) (A B : J → ℂ) (z : ℂ) := ∏ j ∈ s, (A j*z+B j)

def affineGrad (s : Finset J) (A B : J → ℂ) (z : ℂ) :=
  ∑ j ∈ s, A j*affineProd (s.erase j) A B z

theorem grad_insert (s : Finset J) {i : J} (hi : i ∉ s) (A B : J → ℂ) (z : ℂ) :
    affineGrad (insert i s) A B z =
      A i*affineProd s A B z + (A i*z+B i)*affineGrad s A B z := by
  rw [affineGrad,Finset.sum_insert hi,Finset.erase_insert hi,affineGrad,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : j ≠ i := by rintro rfl; contradiction
  rw [Finset.erase_insert_of_ne he.symm,affineProd,Finset.prod_insert
    (show i ∉ s.erase j from fun h => hi (Finset.mem_erase.mp h).2),affineProd]
  ring

theorem integrate_prod (h : NormalMoments P Z N) (s : Finset J)
    (A B : J → ℂ) (hs : s.card ≤ N) :
    Integration P Z (N-s.card) (fun i => affineProd s A B (Z i))
      (fun i => affineGrad s A B (Z i)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.card_empty,Nat.sub_zero] at hk
    simp only [affineProd,affineGrad,Finset.prod_empty,Finset.sum_empty,mul_zero,
      mul_one,avg_const,h.vanish hk]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs ⊢
    have hh := ih (by omega)
    rw [show N-s.card=N-(s.card+1)+1 by omega] at hh
    simp only [grad_insert s hi,affineProd,Finset.prod_insert hi]
    exact hh.affine (A i) (B i)

theorem wick_scalar (h : NormalMoments P Z N) (s : Finset J)
    (A B : J → ℂ) (hs : s.card ≤ N) :
    avg P (fun i => (Z i:ℂ)*affineProd s A B (Z i)) =
    ∑ j ∈ s, A j * avg P (fun i => affineProd (s.erase j) A B (Z i)) := by
  have he := integrate_prod h s A B hs 0 (Nat.zero_le _)
  simpa only [hermiteTest,Nat.zero_add,pow_one,Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul,
    affineGrad,avg_sum,avg_mul] using he

end Quadrature
end Visibility
