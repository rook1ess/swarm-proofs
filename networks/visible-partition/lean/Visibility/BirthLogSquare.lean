module
public import Visibility.MarkedBirthChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


variable {c : ℝ}

theorem star_gap (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) (k : ℕ) :
    M.gapTotal t k Q ^ 2 ≤
      (4*Fintype.card L*postBudget M t b Q)*(4*b^2)^k := by
  have he (a) : M.squareGap t a k Q ≤ 4*pointBudget M t b a Q*(4*b^2)^k :=
    (M.joint_square sm hu a k Q).trans_eq (by unfold pointBudget; ring)
  apply (M.gap_square t k Q).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => he a)
    (Nat.cast_nonneg _)).trans_eq
  rw [← Finset.sum_mul,← Finset.mul_sum]
  unfold postBudget
  ring

theorem log_square_bound {x y a w T : ℝ} (k : ℕ)
    (h : |x| ≤ c^k * (a*y+w*b^k)) (hy : y^2 ≤ T*(4*b^2)^k) :
    x^2 ≤ (2*a^2*T+2*w^2)*(4*(b*c)^2)^k := by
  have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [mul_pow] at hs
  apply hs.trans
  have he : (a*y+w*b^k)^2 ≤ (2*a^2*T+2*w^2)*(4*b^2)^k := by
    have hb : (b^k)^2 ≤ (4*b^2)^k := by
      rw [← pow_mul,mul_comm k,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg b) (by nlinarith [sq_nonneg b]) _
    linarith only [sq_nonneg (a*y-w*b^k),mul_le_mul_of_nonneg_left hy (sq_nonneg a),
      mul_le_mul_of_nonneg_left hb (sq_nonneg w)]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg (c^k))).trans_eq
  rw [mul_left_comm,← pow_mul,mul_comm k 2,pow_mul,← mul_pow]
  congr 2
  ring

def logRisk (q n : ℕ) (t b D : ℝ) :=
  2*(2*exp (t*b))^2*(4*q*D)+2*(exp t*((2*t^2+t)/n))^2

theorem entropy_term_square (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hc : b ≤ c) (hi : d⁻¹ ≤ c)
    (h₂ : 2 ≤ c) (Q : FiniteLaw (Labels n L)) (k : ℕ) :
    M.entropyTerm t k Q ^ 2 ≤
      logRisk (Fintype.card L) n t b (postBudget M t b Q)*(4*(b*c)^2)^k := by
  have he := M.entropy_estimate ht hd sm hw hc hi h₂ k Q
  rw [mul_assoc (exp t),mul_comm (b^k),← mul_assoc (exp t)] at he
  exact log_square_bound k he (star_gap M sm (fun a i => (hw a i).2) Q k)

theorem point_entropy (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hc : b ≤ c) (hi : d⁻¹ ≤ c)
    (h₂ : 2 ≤ c) (Q : FiniteLaw (Labels n L)) :
    (M.birthKL t Q-M.psi t (emp Q))^2 ≤ exp (-t)*exp (t*(4*(b*c)^2)) *
      logRisk (Fintype.card L) n t b (postBudget M t b Q) := by
  let x := M.birthKL t Q-M.psi t (emp Q)
  let R := logRisk (Fintype.card L) n t b (postBudget M t b Q)
  have hs := ((M.entropy_series ht.le sm (fun a i => (hw a i).2) Q).mul_left
    (2*x)).sub ((pois_total t).mul_right (x^2))
  have hg := quadratic_majorant t (b*c) 1 R
  rw [mul_one] at hg
  have he : x^2 = 2*x*(M.birthKL t Q-M.psi t (emp Q))-1*x^2 := by unfold x; ring
  change x^2 ≤ _
  rw [he]
  apply le_of_tendsto_of_tendsto hs hg
  apply Eventually.of_forall
  intro s
  apply Finset.sum_le_sum
  intro k _
  simp only [one_pow,mul_one]
  have h : 2*x*M.entropyTerm t k Q-x^2 ≤ R*(4*(b*c)^2)^k := by
    linarith only [sq_nonneg (x-M.entropyTerm t k Q),entropy_term_square M ht hd sm hw hc hi h₂ Q k]
  linarith only [mul_le_mul_of_nonneg_left h (pois_nonneg ht.le k)]

end Side
end Visibility
