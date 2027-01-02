module
public import Visibility.RatioVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Dissipation
open NoiseFloor Function Real Astra.Binary
variable {n : ℕ} {p : Edge n → FiniteLaw Bool} {R : Fin n → Graph n → ℝ} {C : ℝ}

open Pin
variable {X : Type*} [Fintype X] {P Q : FiniteLaw X} {K : ℝ}

def frequent (P Q : FiniteLaw X) (x : X) := P.weight x ≤ 2*Q.weight x

theorem frequent_mass (P Q : FiniteLaw X) : 1/2 ≤ prob Q (frequent P Q) := by
  have he : 2*prob Q (fun x => ¬ frequent P Q x) ≤ 1 := by
    apply le_trans _ P.total.le
    rw [prob,expect,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : frequent P Q x
    · simp [hit,h,P.nonneg]
    have hl := (not_le.mp h).le
    simpa [hit,h] using hl
  rw [prob_compl] at he
  linarith

theorem frequent_lower (hp : ∀ x, 0 < P.weight x) (hq : ∀ x, 0 < Q.weight x)
    (hk : 0 ≤ K) (h : KL Q P ≤ K) :
    1 ≤ exp (2*(K+1)) * prob P (frequent P Q) := by
  have hl := event_kl hq hp (frequent P Q) (2*(K+1))
  linarith [mul_le_mul_of_nonneg_left (frequent_mass P Q) (by positivity : 0 ≤ 2*(K+1))]

theorem reverse_variance (hp : ∀ x, 0 < P.weight x) (hq : ∀ x, 0 < Q.weight x)
    (hk : 0 ≤ K) (h : KL Q P ≤ K) (hh : 2 ≤ KL P Q) :
    KL P Q ^ 2 ≤ 4*exp (2*(K+1)) * P.covariance (logRatio P Q) (logRatio P Q) := by
  let D := KL P Q
  let A := frequent P Q
  have hv (x) : hit A x * (D/2)^2 ≤ (logRatio P Q x - D)^2 := by
    by_cases hx : A x
    · have he : logRatio P Q x ≤ 1 := (log_le_sub_one_of_pos (div_pos (hp x) (hq x))).trans
        (by linarith [(div_le_iff₀ (hq x)).mpr (show P.weight x ≤ 2*Q.weight x from hx)])
      rw [hit,ite_eq_left hx,one_mul,← neg_sq (logRatio P Q x - D)]
      exact pow_le_pow_left₀ (by unfold D;linarith) (by unfold D;linarith) 2
    rw [hit,ite_eq_right hx,zero_mul]
    exact sq_nonneg _
  have hu := expect_mono P hv
  rw [expect_mul_right] at hu
  have hs := mul_le_mul_of_nonneg_left hu (exp_pos (2*(K+1))).le
  have hs' := mul_le_mul_of_nonneg_right (frequent_lower hp hq hk h) (sq_nonneg (D/2))
  rw [one_mul,mul_assoc] at hs'
  have he := hs'.trans hs
  rw [covariance_centered]
  change D^2 ≤ 4*exp (2*(K+1)) * P.expect (fun x => (logRatio P Q x-D)*(logRatio P Q x-D))
  simp only [← sq]
  linarith only [he]

end Dissipation
end Visibility
