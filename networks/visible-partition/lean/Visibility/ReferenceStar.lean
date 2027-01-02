module
public import Visibility.EntropyBounds

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Function Astra.Binary GraphKL
namespace Star
variable {n k : ℕ} {t b : ℝ}

theorem ref_factor (sm : Small (t/n) b) (z : Fin k → Fin n) (hi : Injective z) :
    factor t z * (reference (Fin n) (t/n)).weight (neighbors z) =
      exp t * vacuum (fun _ => t/n) z := by
  have he : (occupied z).card = k := by
    rw [occupied,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  have hv : Valid (fun _ : Fin n => 1) (t/n) := by intro i; simpa using sm.domain
  rw [neighbors,reference,trial_bits _ _ hv,he]
  simp only [factor,hi,↓reduceIte,Finset.prod_const_one,mul_one,vacuum]
  have h := sm.pos.ne'
  field_simp

theorem ref_bound (hn : 0 < (n:ℝ)) (sm : Small (t/n) b) (z : Fin k → Fin n)
    (hi : Injective z) :
    |log (factor t z * (reference (Fin n) (t/n)).weight (neighbors z))| ≤
      (2*t^2+k*t)/n := by
  have he := vacuum_control (fun _ : Fin n => t/n) sm.pos.le (fun _ => sm.pos.le)
    (fun _ => le_rfl) sm.half z
  have hp := vacuum_pos (fun _ => t/n) (fun _ => sm.half) z
  have hs : (∑ _ : Fin n, t/n) = t := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  rw [ref_factor sm z hi,log_mul (exp_pos _).ne' hp.ne',log_exp,add_comm]
  rw [hs] at he
  exact he.trans_eq (by field_simp)

end Star

namespace SBM
open Visibility.Star
variable {L : Type*} [Fintype L] {n k : ℕ} (M : SBM L) {t b : ℝ}

def birthLog (t : ℝ) (Q : FiniteLaw (Labels n L)) (y : Obs (Fin n)) :=
  log ((M.birth t Q).weight y / (reference (Fin n) (t/n)).weight y)

def logTerm (t : ℝ) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :=
  M.listMass t Q z * (M.birthLog t Q (neighbors z) - 1) + 1

theorem logTerm_estimate (hn : 0 < (n:ℝ)) (sm : Small (t/n) b)
    (hu : ∀ a i, M.kernel a i ≤ b) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :
    |M.logTerm t Q z - Λ (M.listMass t Q z)| ≤ exp t * b^k * ((2*t^2+k*t)/n) := by
  have ht : 0 < t := by simpa using (lt_div_iff₀ hn).mp sm.pos
  have hb := sm.hpos
  by_cases hi : Injective z
  · have hf : 0 < factor t z := by
      simp only [factor,hi,↓reduceIte]
      exact div_pos (exp_pos _) (pow_pos sm.pos _)
    have hp := M.birth_pos sm hu Q (neighbors z)
    have hr : 0 < (reference (Fin n) (t/n)).weight (neighbors z) := null_pos sm.domain _
    have he : M.birthLog t Q (neighbors z) = log (M.listMass t Q z) -
        log (factor t z * (reference (Fin n) (t/n)).weight (neighbors z)) := by
      rw [birthLog,M.mass_factor sm hu,log_div hp.ne' hr.ne',log_mul hf.ne' hp.ne',
        log_mul hf.ne' hr.ne']
      ring
    rw [logTerm,he,Λ]
    rw [show ∀ x a b : ℝ, x * (a - b - 1) + 1 - (x*a-x+1) = -(x*b) by intros;ring,
      abs_neg,abs_mul,abs_of_nonneg (M.listed_nonneg sm hu _ _)]
    exact mul_le_mul (M.listMass_upper sm hu _ _) (ref_bound hn sm z hi) (abs_nonneg _)
      (by positivity)
  · have hz : M.listMass t Q z = 0 := by rw [M.mass_factor sm hu];simp [factor,hi]
    rw [logTerm,hz,Λ]
    simp only [zero_mul,zero_add,sub_self,abs_zero]
    positivity

end SBM
end Visibility
