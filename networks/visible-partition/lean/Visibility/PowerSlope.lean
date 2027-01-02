module
public import Visibility.SignPower
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature

def mixPower (t : ℝ) (k : ℕ) (u : ℝ) :=
  (1-t) + t/2*((1+u)^(k+1) + |1-u|^(k+1))

def scalePower (t : ℝ) (k : ℕ) (u : ℝ) := 1 + k*t*u^2

variable {t u : ℝ} {k : ℕ}

theorem mix_nonneg (ht : t ∈ Set.Icc (1/2:ℝ) 1) (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ mixPower t k u := by
  have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1
  exact add_nonneg (sub_nonneg.mpr ht.2) (by positivity)

theorem scale_pos (ht : 1/2 ≤ t) (k : ℕ) (u : ℝ) : 0 < scalePower t k u := by
  have ht₀ : 0 ≤ t := le_trans (by norm_num) ht
  unfold scalePower
  positivity

theorem slopeSign (ht : t ∈ Set.Icc (1/2:ℝ) 1) (hk : 2 ≤ k) (hu : 0 ≤ u)
    (hne : u ≠ 1) :
    ∃ s : ℝ, HasDerivAt (fun v : ℝ => |1-v|) s u ∧ s*|1-u| = u-1 ∧
      (1+u)^k*(1-k*t*u) + |1-u|^k*(s+k*t*u*s) ≤ 2*k*(1-t)*u := by
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨-1,?_,?_,?_⟩
    · apply ((hasDerivAt_id' u).const_sub 1).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with v hv using abs_of_pos (sub_pos.mpr hv)
    · rw [abs_of_pos (sub_pos.mpr h)]
      ring
    · rw [abs_of_pos (sub_pos.mpr h)]
      linarith only [nearSign hu ht.1 k]
  · refine ⟨1,?_,?_,?_⟩
    · apply ((hasDerivAt_id' u).sub_const 1).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with v hv using (abs_of_neg (sub_neg.mpr hv)).trans (by ring)
    · rw [abs_of_neg (sub_neg.mpr h)]
      ring
    · rw [abs_of_neg (sub_neg.mpr h),neg_sub]
      linarith only [farSign h.le ht.1 ht.2 hk]

theorem mix_slope (ht : t ∈ Set.Icc (1/2:ℝ) 1) (hk : 2 ≤ k) (hu : 0 ≤ u)
    (hne : u ≠ 1) :
    ∃ b, HasDerivAt (mixPower t k) b u ∧
      b * scalePower t k u ≤ ((k:ℝ)+1)*k*t*u*mixPower t k u := by
  obtain ⟨s,hs,he,h⟩ := slopeSign ht hk hu hne
  have hd := ((((hasDerivAt_id' u).const_add 1).pow (k+1)).add
    (hs.pow (k+1))).const_mul (t/2)
  refine ⟨_,hd.const_add (1-t),?_⟩
  have H := mul_le_mul_of_nonneg_left h
    (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (div_nonneg
      (le_trans (by norm_num) ht.1) (by norm_num : (0:ℝ) ≤ 2)))
  have e : |1-u| = s*(u-1) := by
    rw [← he,← mul_assoc,← sq]
    have es : s^2*|1-u|^2 = 1*|1-u|^2 := by
      rw [← mul_pow,he,sq_abs]
      ring
    rw [mul_right_cancel₀ (pow_ne_zero 2 (abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm))) es,one_mul]
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,scalePower,mixPower,
    pow_succ (1+u) k,pow_succ |1-u| k]
  have he' := congrArg (fun r => (((k:ℝ)+1)*k*t*u*t/2)*|1-u|^k*r) e
  linarith only [H,he']

end Quadrature
end Visibility
