module
public import Visibility.Thinning
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
open Real
variable {Y : Type*} [Fintype Y] (P : FiniteLaw Y) {m : ℕ} {f : Y → ℝ} {u : ℝ}

theorem exponential_mean (hf : ∀ y, |f y| ≤ 1) (h₀ : P.expect f = 0)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    P.expect (fun y => exp (u*f y)) ≤ exp (u^2) := by
  have hh (y) : exp (u*f y) ≤ (u^2 + 1) + u*f y := by
    have hb : |u*f y| ≤ u := by
      rw [abs_mul,abs_of_nonneg hu.1]
      exact mul_le_of_le_one_right hu.1 (hf _)
    have hc := abs_exp_sub_one_sub_id_le (hb.trans hu.2)
    have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at he
    linarith [(abs_le.mp hc).2]
  apply (P.expect_mono hh).trans
  rw [expect_add,expect_const,expect_mul_left,h₀,mul_zero,add_zero]
  exact add_one_le_exp _

theorem iid_upper (hf : ∀ y, |f y| ≤ 1) (h₀ : P.expect f = 0)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    prob (FiniteLaw.pi (fun _ : Fin m => P)) (fun v => 2*u*m ≤ ∑ i, f (v i)) ≤
      exp (-(u^2*m)) := by
  let Q := FiniteLaw.pi (fun _ : Fin m => P)
  have hi (v : Fin m → Y) : hit (fun w => 2*u*m ≤ ∑ i, f (w i)) v * exp (2*u^2*m) ≤
      ∏ i, exp (u*f (v i)) := by
    rw [← Real.exp_sum,← Finset.mul_sum]
    unfold hit
    split
    · rename_i h
      rw [one_mul,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left h hu.1]
    · rw [zero_mul]
      exact (exp_pos _).le
  have h := Q.expect_mono hi
  rw [expect_mul_right] at h
  have he := expect_pi_product (fun _ : Fin m => P) (fun _ y => exp (u*f y))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  have hp := pow_le_pow_left₀ (expect_nonneg P (fun y => (exp_pos (u*f y)).le))
    (exponential_mean P hf h₀ hu) m
  rw [← exp_nat_mul] at hp
  apply le_of_mul_le_mul_right _ (exp_pos (2*u^2*m))
  rw [← exp_add,show -(u^2*(m:ℝ))+2*u^2*m = m*u^2 by ring]
  exact h.trans (he.le.trans hp)

theorem iid_tail [NeZero m] (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    prob (FiniteLaw.pi (fun _ : Fin m => P)) (fun v =>
      2*u ≤ |(uniform (Fin m)).expect (fun i => f (v i)) - P.expect f|) ≤
      2*exp (-(u^2*m)) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have he := P.expect_nonneg fun y => (hf y).1
  have he' := (P.expect_mono (fun y => (hf y).2)).trans_eq (P.expect_const _)
  let g := fun y => f y - P.expect f
  have hg (y) : |g y| ≤ 1 := by
    unfold g
    rw [abs_le]
    constructor <;> linarith [(hf y).1,(hf y).2]
  have hg₀ : P.expect g = 0 := by simp [g]
  have h := iid_upper P hg hg₀ hu m
  have h' := iid_upper P (f := fun y => -g y) (fun y => by rw [abs_neg]; exact hg y)
    (by simp [hg₀]) hu m
  rw [two_mul (exp _)]
  refine le_trans ?_ ((prob_union _ _ _).trans (add_le_add h h'))
  apply prob_mono
  intro v hv
  rw [expect_uniform,Fintype.card_fin,le_abs] at hv
  simp only [g,Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases hv with h|h
  · left; rw [le_sub_iff_add_le,le_div_iff₀ hm] at h; linarith
  · right; rw [neg_sub,le_sub_iff_add_le] at h
    have hh : (∑ i, f (v i)) / m ≤ P.expect f - 2*u := by linarith
    linarith [(div_le_iff₀ hm).mp hh]

end Net
end Visibility
