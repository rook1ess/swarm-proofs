module
public import Visibility.PopulationGap

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

def history (z : Y) := emp ((M.iid n).posterior K z)
def population := pooled ((M.iid n).output K) (history M K)

def pointCount (a : L) (x : Labels n L) :=
  (uniform (Fin n)).expect (fun i => indic (labelsAt n i) a x)

theorem coord_average (Q : FiniteLaw (Labels n L)) (a : L) :
    action (emp Q) (position a) = Q.expect (pointCount a) := by
  change Visibility.Star.eval (position a) (emp Q) = _
  rw [emp_as_pool,Visibility.Star.pool_eval]
  exact swap_expect (uniform (Fin n)) Q (fun i => indic (labelsAt n i) a)

theorem count_mean (a : L) (n : ℕ) [NeZero n] :
    (M.iid n).expect (pointCount a) = M.prior.weight a := by
  unfold pointCount
  rw [swap_expect]
  apply Eq.trans _ (expect_const (uniform (Fin n)) _)
  apply expect_congr
  intro i
  have h := iid_mean M.prior (fun c => if c = a then (1:ℝ) else 0) i
  exact h.trans (by simp [expect])

theorem count_fluctuation (a : L) (n : ℕ) [NeZero n] :
    (M.iid n).expect (fun x => (pointCount a x - M.prior.weight a)^2) ≤ 4/n := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let F := fun (_ : Fin n) (c : L) => if c = a then (1:ℝ) else 0
  let P := fun _ : Fin n => M.prior
  have hb (i c) : |F i c| ≤ 1 := by unfold F;split <;> simp
  have hv := Listing.total_variance P F hb
  rw [covariance_centered,Listing.total_mean] at hv
  have he (i : Fin n) : (P i).expect (F i) = M.prior.weight a := by simp [P,F,expect]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← sq] at hv
  have heq (x : Labels n L) :
      (pointCount a x-M.prior.weight a)^2 =
      ((Listing.totalValue F x-n*M.prior.weight a)^2)/(n:ℝ)^2 := by
    rw [pointCount,expect_uniform,Fintype.card_fin,Listing.totalValue]
    unfold F indic labelsAt;field_simp
  simp only [heq,expect_div]
  exact (div_le_div_of_nonneg_right hv (sq_nonneg (n:ℝ))).trans_eq (by field_simp;ring)

theorem population_prior : M.HasPrior (population M K) := by
  intro a
  change action (pooled ((M.iid n).output K) (history M K)) (position a) = M.prior.weight a
  have he := pooled_eval ((M.iid n).output K) (history M K) (position a).continuous
  apply he.trans
  change ((M.iid n).output K).expect (fun z => action (history M K z) (position a)) = _
  simp only [history,coord_average,replica_marginal,count_mean M]

theorem center_spread (a : L) :
    spread ((M.iid n).output K) (history M K) (position a) ≤ 4/n := by
  apply (spread_center _ _ _ (M.prior.weight a)).trans
  apply le_trans _ (count_fluctuation M a n)
  rw [← replica_marginal (M.iid n) K]
  apply expect_mono
  intro y
  rw [history,coord_average]
  simpa only [expect_sub,expect_const] using
    ((M.iid n).posterior K y).sq_expect_le_expect_sq (fun x => pointCount a x-M.prior.weight a)

end ReplicaMetric
end Visibility
