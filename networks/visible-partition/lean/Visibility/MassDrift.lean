module
public import Visibility.InjectionSquare
public import Visibility.ObserveStar
public import Visibility.EntropyTilt

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

theorem rescale_square {x y z : ℝ} (hz : |z| ≤ 1) :
    y*(x*z^2) ≤ 2*(x*z)^2+(x-y)^2 := by
  have h : z^2 ≤ 1 := by simpa using sq_le_sq.mpr (hz.trans (le_abs_self (1:ℝ)))
  linarith only [mul_le_of_le_one_right (sq_nonneg (x-y)) h,sq_nonneg ((2*x-y)*z),
    sq_nonneg (x*z),sq_nonneg (x-y)]

omit [DecidableEq L] in
theorem plain_sq_sum (g : L → ℝ) :
    (∑ a, g a)^2 ≤ (Fintype.card L:ℝ) * ∑ a, (g a)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : L => (1:ℝ)) g

def oldDelta (t : ℝ) (l : L) (Q : FiniteLaw (Labels n L)) (y : Obs (Fin n)) (i : Fin n) :=
  (message (Q.posterior (M.updateOld t) y) (labelsAt n i)).val l -
    (message Q (labelsAt n i)).val l

omit [NeZero n] in
theorem old_delta (t : ℝ) (l : L) (Q : FiniteLaw (Labels n L)) (y : Obs (Fin n)) (i : Fin n) :
    M.oldDelta t l Q y i =
      (Q.posterior (M.updateOld t) y).expect (tagDelta Q l i) := by
  unfold tagDelta centered
  rw [expect_sub,expect_const]
  rfl

omit [NeZero n] in
theorem total_injection (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (l : L) (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (i : Fin n) :
    M.listMass t Q z * M.oldDelta t l Q (neighbors z) i =
      ∑ a, M.injection t a l Q z i := by
  rw [M.old_delta,M.mass_factor sm hu,← M.update_output,mul_assoc,obs_eval,
    ← expect_mul_left]
  unfold injection
  rw [← expect_fintype_sum]
  apply expect_congr
  intro x
  simp only [M.list_factor sm hu,← Finset.mul_sum]
  change factor t z * ((M.prior.expect
    (fun a => (M.fan t a x).weight (neighbors z))) * tagDelta Q l i x) =
    tagDelta Q l i x * (factor t z * M.prior.expect (fun a => (M.fan t a x).weight (neighbors z)))
  ring

def massSq (t : ℝ) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (positions n k).expect fun z => (M.listMass t Q z - M.mass t (kids Q z))^2

theorem mass_square (t : ℝ) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    M.massSq t k Q ≤ (Fintype.card L:ℝ) * ∑ a, M.squareGap t a k Q := by
  unfold massSq squareGap
  rw [← expect_fintype_sum,← expect_mul_left]
  apply expect_mono
  intro z
  rw [listMass,mass,← Finset.sum_sub_distrib]
  exact plain_sq_sum _

def oldMean (t : ℝ) (l : L) (Q : FiniteLaw (Labels n L)) (y : Obs (Fin n)) :=
  (uniform (Fin n)).expect fun i => M.oldDelta t l Q y i ^ 2

def oldTerm (t : ℝ) (l : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (positions n k).expect fun z => M.listMass t Q z * M.oldMean t l Q (neighbors z)

end SBM
end Visibility
