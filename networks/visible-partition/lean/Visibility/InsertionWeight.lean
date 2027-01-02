module
public import Visibility.ChordMajorant

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}


theorem rank_price {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (j:ℝ)*2^j ≤ a⁻¹ + a*16^j := by
  have hj : (j:ℝ) ≤ 2^j := by exact_mod_cast (@Nat.lt_two_pow_self j).le
  calc
    _ ≤ (2:ℝ)^j*2^j := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = (4:ℝ)^j := by rw [← mul_pow];norm_num
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ ha
      rw [mul_add,mul_inv_cancel₀ ha.ne',← mul_assoc a a,
        show (16:ℝ)^j = ((4:ℝ)^j)^2 by rw [← pow_mul,mul_comm j,pow_mul];norm_num]
      linarith only [sq_nonneg (1-a*4^j),sq_nonneg (a*4^j)]

theorem weight_bound {t a x y z : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (h : x ≤ 2^(k+1)*y) (hy : 0 ≤ y) (hz : y ≤ z) :
    t*(pois t k*x) ≤ a⁻¹*(pois t (k+1)*y)+a*(pois t (k+1)*16^(k+1)*z) := by
  have hp := pois_nonneg ht (k+1)
  have he := mul_le_mul_of_nonneg_left h (mul_nonneg ht (pois_nonneg ht k))
  rw [← pois_next] at he
  rw [← mul_assoc,← pois_next]
  apply he.trans
  calc
    _ = ((k+1:ℕ):ℝ)*2^(k+1)*(pois t (k+1)*y) := by ring
    _ ≤ (a⁻¹+a*16^(k+1))*(pois t (k+1)*y) :=
      mul_le_mul_of_nonneg_right (rank_price ha _) (mul_nonneg hp hy)
    _ = a⁻¹*(pois t (k+1)*y)+a*(pois t (k+1)*16^(k+1)*y) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz (by positivity)) ha.le)

end Leaf
end Visibility
