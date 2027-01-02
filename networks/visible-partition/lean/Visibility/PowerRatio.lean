module
public import Visibility.PowerSlope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Set
variable {t u : ℝ} {k : ℕ}

def quotientPower (t : ℝ) (k : ℕ) (u : ℝ) :=
  (mixPower t k u)^2 / (scalePower t k u)^(k+1)

theorem quotient_slope (ht : t ∈ Icc (1/2:ℝ) 1) (hk : 2 ≤ k) (hu : 0 ≤ u)
    (hne : u ≠ 1) : ∃ d ≤ (0:ℝ), HasDerivAt (quotientPower t k) d u := by
  obtain ⟨b,hb,h⟩ := mix_slope ht hk hu hne
  have hv : HasDerivAt (scalePower t k) (k*t*(2*u)) u := by
    have H := (((hasDerivAt_id' u).pow 2).const_mul ((k:ℝ)*t)).const_add 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] at H
    exact H
  have hs := scale_pos ht.1 k u
  refine ⟨_,?_,(hb.pow 2).div (hv.pow (k+1)) (pow_ne_zero _ hs.ne')⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,
    Nat.cast_one,pow_succ (scalePower t k u) k]
  have hn := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mix_nonneg ht hu k)) (pow_nonneg hs.le k))
  linarith only [hn]

theorem quotient_down (ht : t ∈ Icc (1/2:ℝ) 1) (hk : 2 ≤ k) {S : Set ℝ}
    (hs : Convex ℝ S) (hS : ∀ y ∈ interior S, 0 ≤ y ∧ y ≠ 1) :
    AntitoneOn (quotientPower t k) S := by
  have he (y) (hy : y ∈ interior S) := quotient_slope ht hk (hS y hy).1 (hS y hy).2
  apply antitoneOn_of_deriv_nonpos hs
  · have H : Continuous (quotientPower t k) := by
      apply Continuous.div _ _ (fun u => pow_ne_zero _ (scale_pos ht.1 k u).ne')
      · unfold mixPower
        fun_prop
      · unfold scalePower
        fun_prop
    exact H.continuousOn
  · intro y hy
    obtain ⟨d,_,hd⟩ := he y hy
    exact hd.differentiableAt.differentiableWithinAt
  intro y hy
  obtain ⟨d,h,hd⟩ := he y hy
  exact hd.deriv.trans_le h

theorem unit_power (ht : t ∈ Icc (1/2:ℝ) 1) (hk : 2 ≤ k) (hu : 0 ≤ u) :
    mixPower t k u ^ 2 ≤ scalePower t k u ^ (k+1) := by
  rw [← div_le_one (pow_pos (scale_pos ht.1 k u) (k+1))]
  have hf : quotientPower t k 0 = 1 := by
    simp only [quotientPower,mixPower,scalePower,add_zero,sub_zero,abs_one,one_pow,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,div_one]
    ring
  rw [← hf]
  have H := quotient_down ht hk (convex_Icc 0 1) (by
    rw [interior_Icc]
    exact fun _ h => ⟨h.1.le,h.2.ne⟩)
  rcases le_total u 1 with h|h
  · exact H (left_mem_Icc.mpr zero_le_one) ⟨hu,h⟩ hu
  have H' := quotient_down ht hk (convex_Ici 1) (by
    rw [interior_Ici]
    exact fun _ h => ⟨zero_le_one.trans (le_of_lt h), (ne_of_lt h).symm⟩)
  exact (H' self_mem_Ici h h).trans
    (H (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)

end Quadrature
end Visibility
