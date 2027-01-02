module
public import Visibility.EntropyTilt

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Visibility.Star Function Real Astra.Binary
variable {L : Type*} [Fintype L] {k n : ℕ} (M : SBM L) {t b c d : ℝ}

theorem listMass_upper (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    M.listMass t Q z ≤ exp t * b^k := by
  have hb := sm.hpos
  rw [← M.prior.expect_const (exp t * b^k)]
  apply Finset.sum_le_sum
  intro a _
  apply le_trans _ (Q.expect_const _).le
  apply expect_mono
  intro x
  have hw := M.full a
  unfold listWeight
  split
  · have hv := vacuum_le (fun i => t/n*M.kernel a (x i))
      (fun _ => (mul_pos sm.pos (M.positive _ _)).le) (fun _ => sm.bound (hu _ _)) z
    have hp : (∏ j, M.kernel a (x (z j))) ≤ b^k := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun j _ => (M.positive a (x (z j))).le) (fun j _ => hu a (x (z j)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      ((mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans_eq (mul_one _))
      hp (Finset.prod_nonneg fun _ _ => (M.positive _ _).le) (exp_pos _).le) hw.le
  · positivity

variable [DecidableEq L]

theorem entropy_compare (ht : 0 < t) (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hc : b ≤ c) (hdc : d⁻¹ ≤ c)
    (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    |Λ (M.listMass t Q z) - Λ (M.mass t (kids Q z))| ≤
      2 * exp (t*b) * c^k * M.jointError t Q z := by
  have hu (a i) := (hw a i).2
  have hb := sm.hpos
  have hc' := sm.top.trans hc
  have ht' : t ≤ t*b := le_mul_of_one_le_right ht.le sm.top
  have hr : 1 ≤ exp (t*b) * c^k := one_le_mul_of_one_le_of_one_le
    (one_le_exp (by positivity)) (one_le_pow₀ hc')
  have he := mul_le_mul (exp_le_exp.mpr ht') (pow_le_pow_left₀ hb.le hc k)
    (pow_nonneg hb.le _) (exp_pos _).le
  have hl : (M.mass t (kids Q z))⁻¹ ≤ exp (t*b) * c^k := by
    apply (one_div _).symm.le.trans
    apply (one_div_le_one_div_of_le (show 0 < exp (-(t*b))*d^k by positivity)
      (M.mass_lower ht.le hd hw (kids Q z))).trans
    rw [one_div,mul_inv,exp_neg,inv_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdc _) (exp_pos _).le
  apply (entropy_tilt hr (M.listed_nonneg sm hu Q z) (M.mass_pos t (kids Q z))
    ((M.listMass_upper sm hu Q z).trans he) ((M.mass_upper hu ht.le _).trans he) hl).trans
  rw [← mul_assoc,← M.new_joint sm hu]
  exact mul_le_mul_of_nonneg_left (mass_gap _ _ _ _) (by have := zero_le_one.trans hc'; positivity)

end SBM
end Visibility
