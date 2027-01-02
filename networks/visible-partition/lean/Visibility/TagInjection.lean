module
public import Visibility.PointStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def injection (t : ℝ) (a l : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (i : Fin n) :=
  Q.expect fun x => tagDelta Q l i x * M.listWeight t a x z

def injectionGap (t : ℝ) (a l : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (i : Fin n) :=
  Q.expect fun x => tagDelta Q l i x * (M.listWeight t a x z - M.bareWeight t a x z)

theorem injection_gap_sq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a l : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    (positions n k).expect (fun z =>
      (uniform (Fin n)).expect fun i => M.injectionGap t a l Q z i ^ 2) ≤
    4*(M.prior.weight a*exp t)^2*(4*b^2)^k*
      (listScale t b/n+t^2*Q.expect (fun x => M.labelErr a x ^ 2)) := by
  have h (z : Fin k → Fin n) (i : Fin n) : M.injectionGap t a l Q z i ^ 2 ≤
      Q.expect (fun x => (M.listWeight t a x z - M.bareWeight t a x z)^2) := by
    apply (Q.sq_expect_le_expect_sq _).trans
    apply expect_mono
    intro x
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by simpa using (sq_le_sq.mpr ((tagDelta_le Q l i x).trans (le_abs_self (1:ℝ)))))
  apply (expect_mono _ fun z => (expect_mono _ (h z)).trans_eq (expect_const _ _)).trans
  rw [swap_expect]
  apply (expect_mono Q (M.point_square sm hu a k)).trans_eq
  rw [expect_mul_left,expect_add,expect_const,expect_mul_left]

omit [NeZero n] in
theorem injection_split (a l : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (i : Fin n) :
    M.injection t a l Q z i = M.injectionGap t a l Q z i +
      M.prior.weight a * exp (-t*(M.degree a-1)) *
      Pin.marked (labelsAt n) Q (score l) (M.aProd a k n) Finset.univ z i := by
  unfold injection injectionGap Pin.marked
  rw [← expect_mul_left,← expect_add]
  apply expect_congr
  intro x
  change tagDelta Q l i x * M.listWeight t a x z =
    tagDelta Q l i x * (M.listWeight t a x z - M.bareWeight t a x z) +
    _ * (tagDelta Q l i x * ∏ j, M.kernel a (x (z j)))
  unfold bareWeight; ring

end SBM
end Visibility
