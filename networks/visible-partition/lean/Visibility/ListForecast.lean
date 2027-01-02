module
public import Visibility.ExactStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Visibility.Star Astra.Binary Real
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
    {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def listed (t : ℝ) (a : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) :=
  Q.expect fun x => M.listWeight t a x z

def listGap (t : ℝ) (a : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (positions n k).expect fun z => |M.listed t a Q z - M.star t a (kids Q z)|

omit [DecidableEq L] in
theorem list_predict (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
    (a : L) (Q : FiniteLaw (Labels n L)) :
    (positions n k).expect (fun z => |M.listed t a Q z - M.predicted t a Q z|) ≤
      M.prior.weight a * listError t b n k := by
  let C := (2*t^2*b^2+k*t*b)/n
  have h (z : Fin k → Fin n) :
      |M.listed t a Q z - M.predicted t a Q z| ≤
        M.prior.weight a * (exp t * (C + hit duplicate z) * b^k) := by
    rw [listed,predicted,← expect_sub]
    exact Q.abs_expect_le fun x => M.weight_error sm hu a x z
  apply (expect_mono _ h).trans
  rw [expect_mul_left,expect_mul_right,expect_mul_left,expect_add,expect_const]
  have hb := sm.hpos
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (duplicate_prob n k))
    (exp_pos t).le) (pow_nonneg hb.le _)) (M.prior.nonneg _)

def starError (t b : ℝ) (m n k : ℕ) :=
  listError t b n k + predictionError (L := L) t b m n k

theorem list_forecast (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
    (hm : 0 < m) (a : L) (k : ℕ) (K : Labels n L → FiniteLaw Y) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.listGap t a k) ≤
      M.prior.weight a * starError (L := L) t b m n k := by
  have ht : 0 < t := by simpa using (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos
  have h (Q : FiniteLaw (Labels n L)) :
      M.listGap t a k Q ≤ M.prior.weight a * listError t b n k + M.forecastErr t a k Q := by
    apply (expect_mono (positions n k) (fun z => abs_sub_le (M.listed t a Q z)
      (M.predicted t a Q z) (M.star t a (kids Q z)))).trans
    rw [expect_add]
    exact add_le_add (M.list_predict sm hu a Q) le_rfl
  apply (sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) K m (F := M.listGap t a k)
    (G := fun Q => M.prior.weight a * listError t b n k + M.forecastErr t a k Q) h).trans
  rw [sample_add,Pin.sample_const _ _ _ _ hm,starError,mul_add]
  exact add_le_add le_rfl (M.forecast_bound ht.le sm.hpos.le hu hm a k K)

end SBM
end Visibility
