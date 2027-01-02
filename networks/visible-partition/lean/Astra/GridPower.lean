module

public import Astra.GridShift

@[expose] public section
noncomputable section
namespace Astra.Grid

theorem power_diff {x y b a : ℝ} (hx : x ∈ Set.Icc (0:ℝ) b) (hy : y ∈ Set.Icc (0:ℝ) b)
    (h : |x-y| ≤ a) (k : ℕ) : |x^(k+1)-y^(k+1)| ≤ (k+1:ℝ)*a*b^k := by
  have hb := hx.1.trans hx.2
  have ha := (abs_nonneg _).trans h
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have he : x^(k+1+1)-y^(k+1+1) =
        (x^(k+1)-y^(k+1))*x + y^(k+1)*(x-y) := by ring
    rw [he,Nat.cast_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (pow_nonneg hy.1 _)]
    apply (add_le_add (mul_le_mul ih hx.2 hx.1 (by positivity))
      (mul_le_mul (pow_le_pow_left₀ hy.1 hy.2 _) h (abs_nonneg _) (by positivity))).trans_eq
    ring

variable {x y d a η : ℝ}

theorem eighth_first (hd : d ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) (d+a)) (hy : y ∈ Set.Icc (0:ℝ) (d+a)) (h : |x-y| ≤ a) :
    |x^8-y^8| ≤ 1024*a*(d^4+a^4) := by
  have hz := ha.1
  have hd' := hd.1
  have he := power_diff hx hy h 7
  norm_num at he
  apply he.trans
  have hh : (d+a)^7 ≤ 128*(d^4+a^4) := by
    rcases le_total a d with hu|hu
    · apply (pow_le_pow_left₀ (add_nonneg hd' hz) (by linarith : d+a ≤ 2*d) 7).trans
      rw [mul_pow]
      linarith only [pow_le_pow_of_le_one hd.1 hd.2 (show 4 ≤ 7 by decide),pow_nonneg hz 4]
    apply (pow_le_pow_left₀ (add_nonneg hd' hz) (by linarith : d+a ≤ 2*a) 7).trans
    rw [mul_pow]
    linarith only [pow_le_pow_of_le_one ha.1 ha.2 (show 4 ≤ 7 by decide),pow_nonneg hd' 4]
  linarith only [mul_le_mul_of_nonneg_left hh hz]

theorem eighth_second (hd : 0 ≤ d) (ha : 0 ≤ a) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) (d+a)) (hy : y ∈ Set.Icc (0:ℝ) (d+a)) (h : |x-y| ≤ a) :
    |x^8-y^8| ≤ 1024*(η*d^8+(a/η)^8) := by
  have he := power_diff hx hy h 7
  have hp := hη.1
  norm_num at he
  apply he.trans
  rcases le_total a (η*d) with hh|hh
  · have hs : a ≤ d := hh.trans (mul_le_of_le_one_left hd hη.2)
    have hv := mul_le_mul (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 8 by norm_num))
      (pow_le_pow_left₀ (add_nonneg hd ha) (by linarith : d+a ≤ 2*d) 7) (by positivity) (by positivity)
    rw [mul_pow] at hv
    linarith only [hv,pow_nonneg (div_nonneg ha hp.le) 8]
  · have hs : a ≤ a/η := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right ha hη.2)
    have hu : d ≤ a/η := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
    have hv := mul_le_mul (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 8 by norm_num))
      (pow_le_pow_left₀ (add_nonneg hd ha) (by linarith : d+a ≤ 2*(a/η)) 7) (by positivity) (by positivity)
    rw [mul_pow] at hv
    linarith only [hv,mul_nonneg hp.le (pow_nonneg hd 8)]

end Astra.Grid
