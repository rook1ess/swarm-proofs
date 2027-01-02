module
public import Visibility.ProductSquare
public import Visibility.CavityError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def listScale (t b : ℝ) := (2*t^2*b^2 + t*b)^2 + 1

theorem square_add {u a c : ℝ} (h : |u| ≤ a+c) : u^2 ≤ 2*a^2 + 2*c^2 := by
  have hh := sq_le_sq.mpr (h.trans (le_abs_self _))
  linarith [sq_nonneg (a-c)]

theorem list_cost (ht : 0 ≤ t) (hb : 0 ≤ b) (k : ℕ) :
    (b^k)^2 * (((2*t^2*b^2+k*t*b)^2+(k:ℝ)^2)) ≤ (4*b^2)^k*listScale t b := by
  have h₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hk : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (@Nat.lt_two_pow_self k).le
  have he : 2*t^2*b^2+k*t*b ≤ (2:ℝ)^k * (2*t^2*b^2+t*b) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) h₁)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ht) hb).trans_eq (by ring))
  apply (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (by positivity) he 2)
    (pow_le_pow_left₀ (by positivity) hk 2)) (sq_nonneg (b^k))).trans_eq
  have hpow (x : ℝ) : (x^k)^2 = (x^2)^k := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  rw [listScale,mul_pow,mul_pow,hpow,hpow]
  norm_num
  ring

omit [DecidableEq L] in
theorem listed_square (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    (positions n k).expect (fun z => (M.listed t a Q z - M.predicted t a Q z)^2) ≤
      2*(M.prior.weight a*exp t)^2*(4*b^2)^k*(listScale t b/n) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : 0 ≤ t := by simpa using ((lt_div_iff₀ hn).mp sm.pos).le
  let c := 2*t^2*b^2+k*t*b
  let w := M.prior.weight a * exp t * b^k
  have hh (z : Fin k → Fin n) :
      (M.listed t a Q z - M.predicted t a Q z)^2 ≤
      2*w^2*((c/n)^2+hit duplicate z) := by
    have hz : |M.listed t a Q z - M.predicted t a Q z| ≤ w*(c/n)+w*hit duplicate z := by
      rw [listed,predicted,← expect_sub]
      apply (Q.abs_expect_le fun x => M.weight_error sm hu a x z).trans_eq
      unfold w c; ring
    apply (square_add hz).trans
    have h := hit_mem duplicate z
    nlinarith only [mul_le_mul_of_nonneg_left (show hit duplicate z ^ 2 ≤ hit duplicate z by
      nlinarith [h.1,h.2]) (sq_nonneg w)]
  apply (expect_mono _ hh).trans
  rw [expect_mul_left,expect_add,expect_const]
  have he : (c/(n:ℝ))^2 ≤ c^2/n := by
    rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) hn (by nlinarith)
  apply (mul_le_mul_of_nonneg_left (add_le_add he (duplicate_prob n k)) (by positivity : 0 ≤ 2*w^2)).trans
  have hv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (list_cost ht sm.hpos.le k) hn.le) (sq_nonneg (M.prior.weight a*exp t))
  unfold w c
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

end SBM
end Visibility
