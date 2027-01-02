module

public import Astra.RateWall

@[expose] public section
noncomputable section
namespace Astra.Ramp

def offset (n x : ℝ) (j : ℕ) := x+2*j/n
def charge (D n x : ℝ) (j : ℕ) := n*cost D (offset n x j)

variable {D n : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (x : ℝ) (j : ℕ)
include hD hn

theorem mark :
    charge D n (x+1/n) j-charge D n x j ≤ rate D (offset n x j)+D/n := by
  have hh := advance hD hn (offset n x j) 1
  rw [mul_one,one_pow,mul_one] at hh
  unfold charge
  rw [show offset n (x+1/n) j = offset n x j+1/n by unfold offset; ring]
  exact hh

theorem next :
    charge D n x (j+1)-charge D n x j ≤ 2*rate D (offset n x j)+4*D/n := by
  have hh := advance hD hn (offset n x j) 2
  unfold charge
  rw [show offset n x (j+1) = offset n x j+2/n by unfold offset; push_cast; ring]
  exact hh.trans_eq (by ring)

theorem bend {l : ℕ} (hl : 2*l ≤ j) :
    charge D n x (j+l)-charge D n x j + (charge D n x (j-l)-charge D n x j) ≤
      8*D*l^2/n := by
  have hu := advance hD hn (offset n x j) (2*l)
  have hv := advance hD hn (offset n x j) (-(2*l))
  unfold charge
  rw [show offset n x (j+l) = offset n x j+2*l/n by unfold offset; push_cast; ring,
    show offset n x (j-l) = offset n x j+(-(2*l))/n by
      unfold offset; rw [Nat.cast_sub (show l ≤ j by omega)]; ring]
  exact (add_le_add hu hv).trans_eq (by ring)

omit hD hn in
theorem rate_range (hD : 0 ≤ D) (hx : x ≤ 1) : rate D x ∈ Set.Icc (0:ℝ) (2*D) :=
  ⟨mul_nonneg (by positivity) (le_max_left _ _),
    mul_le_of_le_one_right (by positivity) (max_le zero_le_one hx)⟩

def weight (B T : ℝ) := (1+6*T)*B

omit hD hn in
theorem outside {T t B : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) (hB : 0 ≤ B)
    (hn : 1 ≤ n) (hx : 1 ≤ x) :
    (x+2*T-2*t)*B+4*n*t*B ≤ n*cost (weight B T) x := by
  have hp := zero_le_one.trans hn
  have hi : x+2*T-2*t+4*n*t ≤ n*(x+6*T) := by
    have ha := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 4*n-2)
    linarith only [ha,mul_le_mul_of_nonneg_right hn (zero_le_one.trans hx),
      mul_le_mul_of_nonneg_right hn hT,hT]
  have hh : x+6*T ≤ (1+6*T)*x^2 := by
    have hl : x ≤ x^2 := by nlinarith
    linarith only [hl,mul_le_mul_of_nonneg_left (hx.trans hl) hT]
  unfold cost weight
  rw [max_eq_right (zero_le_one.trans hx)]
  linarith only [mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left hh hp)) hB]

end Astra.Ramp
