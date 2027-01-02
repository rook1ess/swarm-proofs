module
public import Visibility.PowerRatio

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Set
variable {t a z : ℝ} {k : ℕ}

def signMoment (t a z : ℝ) (l : ℕ) :=
  (1-t)*a^l + t/2*(|a+z|^l + |a-z|^l)

theorem scale_moment (ha : 0 ≤ a) (hu : 0 ≤ z) (t : ℝ) (k : ℕ) :
    signMoment t a (a*z) (k+1) = a^(k+1)*mixPower t k z := by
  rw [signMoment,mixPower,show a + a*z = a*(1+z) by ring,show a - a*z = a*(1-z) by ring]
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ 1+z by positivity),
    mul_pow,mul_pow]
  ring

theorem positive_power (ht : t ∈ Icc (1/2:ℝ) 1) (ha : 0 ≤ a) (hz : 0 ≤ z) (hk : 2 ≤ k) :
    signMoment t a z (k+1)^2 ≤ (a^2+k*t*z^2)^(k+1) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [signMoment,Nat.succ_ne_zero,ne_eq,not_false_eq_true,zero_pow,mul_zero,
      zero_add,zero_sub,abs_neg,abs_of_nonneg hz]
    have H : t/2*(z^(k+1) + z^(k+1)) = t*z^(k+1) := by ring
    rw [H,mul_pow,← pow_mul,mul_comm (k+1) 2,pow_mul]
    have h₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
    have h₃ : 1 ≤ k*t := by nlinarith [ht.1]
    have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    exact (mul_le_of_le_one_left (by positivity) ht').trans
      (pow_le_pow_left₀ (sq_nonneg _) (le_mul_of_one_le_left (sq_nonneg _) h₃) _)
  obtain ⟨v,hv,rfl⟩ : ∃ v, 0 ≤ v ∧ z = a*v :=
    ⟨z/a,div_nonneg hz ha,(mul_div_cancel₀ z h.ne').symm⟩
  rw [scale_moment ha hv,show a^2+k*t*(a*v)^2 = a^2*scalePower t k v by
    unfold scalePower;ring,mul_pow,mul_pow,← pow_mul,mul_comm (k+1) 2,pow_mul]
  exact mul_le_mul_of_nonneg_left (unit_power ht hk hv) (by positivity)

/-- A sharp quadratic coefficient for every integer moment above the first. -/
theorem ternary_power (ht : t ∈ Icc (1/2:ℝ) 1) (ha : 0 ≤ a) (z : ℝ) {l : ℕ}
    (hl : 2 ≤ l) :
    signMoment t a z l ≤ Real.sqrt (a^2+(l-1:ℕ)*t*z^2)^l := by
  have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1
  have hR : 0 ≤ a^2+(l-1:ℕ)*t*z^2 := by positivity
  have hL : 0 ≤ signMoment t a z l :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg ha _)) (by positivity)
  rw [← sq_le_sq₀ hL (by positivity),← pow_mul,mul_comm l 2,pow_mul,Real.sq_sqrt hR]
  rcases eq_or_lt_of_le hl with h|h
  · subst l
    norm_num [signMoment,sq_abs]
    exact le_of_eq (by ring)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  have hh := positive_power ht ha (abs_nonneg z) (by omega : 2 ≤ k)
  rw [sq_abs] at hh
  rcases le_total 0 z with hz|hz
  · rwa [abs_of_nonneg hz] at hh
  rw [abs_of_nonpos hz,signMoment,← sub_eq_add_neg,sub_neg_eq_add,add_comm (|a-z|^(k+1))] at hh
  exact hh

end Quadrature
end Visibility
