module
public import Visibility.FullBurden

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


def testCharge (t b r : ℝ) (f : C(Msg L,ℝ)) :=
  exp (-t)*exp (t*(4*b^2)) *
    ((‖f‖+2*r)^2*(4*Fintype.card L))

theorem point_birth (sm : Small (t/n) b) (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (Q : FiniteLaw (Labels n L)) :
    (M.rootTest t f Q-M.bpValue t (emp Q) f)^2 ≤
      testCharge t b C f * postBudget M t b Q := by
  let G := M.rootTest t f Q-M.bpValue t (emp Q) f
  let R := (‖f‖+2*C)^2*(4*Fintype.card L)*postBudget M t b Q
  have h (k) : M.rootTerm t f k Q ^ 2 ≤ R*(4*b^2)^k := by
    have hh := M.root_estimate sm hu ht f hc (le_refl (0:ℝ))
      (fun u v => by simpa using hl u v) k Q
    rw [mul_zero,add_zero] at hh
    apply (sq_le_sq.mpr (hh.trans (le_abs_self _))).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (M.gap_square t k Q) (sq_nonneg _)).trans
    have h₁ (a) : M.squareGap t a k Q ≤
        4*pointBudget M t b a Q*(4*b^2)^k := (M.joint_square sm hu a k Q).trans_eq
      (by unfold pointBudget; ring)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ => h₁ a) (Nat.cast_nonneg (Fintype.card L)))
      (sq_nonneg _)).trans_eq
    rw [← Finset.sum_mul,← Finset.mul_sum]
    unfold R postBudget; ring
  have hs := ((M.root_series sm hu ht f Q).mul_left (2*G)).sub ((pois_total t).mul_right (G^2))
  have hs' := quadratic_majorant t b 1 R
  rw [mul_one] at hs'
  change G^2 ≤ _
  have eq : G^2 = 2*G*(M.rootTest t f Q-M.bpValue t (emp Q) f)-1*G^2 := by unfold G; ring
  rw [eq,testCharge,mul_assoc (exp _ * exp _)]
  apply le_of_tendsto_of_tendsto hs hs'
  apply Eventually.of_forall
  intro s
  apply Finset.sum_le_sum
  intro k _
  simp only [one_pow,mul_one]
  have hi := (show 2*G*M.rootTerm t f k Q-G^2 ≤ R*(4*b^2)^k by
    linarith only [sq_nonneg (G-M.rootTerm t f k Q),h k])
  linarith only [mul_le_mul_of_nonneg_left hi (pois_nonneg ht k)]

end Side
end Visibility
