module
public import Visibility.ParamTemplate
public import Visibility.FringeChannel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout ScoreTest Astra.Binary
namespace RecoveryFit
variable {k D l : ℕ}

def starValue (h : Mark (Fin k)) (D l : ℕ) := pgf h (l*Net.unit D)

theorem star_ok (h : Mark (Fin k)) (hl : l ≤ 2*D) (y : Obs (Fin k)) :
    starValue h D l y ∈ Set.Icc (0:ℝ) 1 :=
  pgf_interval h (Net.level_bound hl) y

theorem unit_prod {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    u*v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hu.1 hv.1,(mul_le_of_le_one_left hv.1 hu.2).trans hv.2⟩

theorem unit_abs {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : |u| ≤ 1 := by
  rw [abs_of_nonneg hu.1]
  exact hu.2

theorem prod_close {u v x y d : ℝ} (hu : |u| ≤ 1) (hy : |y| ≤ 1)
    (hx : |u-x| ≤ d) (hv : |v-y| ≤ d) : |u*v-x*y| ≤ d+d := by
  apply (abs_sub_le _ (u*y) _).trans
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hu).trans hv)
    ((mul_le_of_le_one_right (abs_nonneg _) hy).trans hx)

end RecoveryFit
namespace SBM
open RecoveryFit
variable {L : Type*} [Fintype L] (M : SBM L) {k D l j : ℕ} [NeZero k] {s b : ℝ}

def interaction (h : Mark (Fin k)) (D l j : ℕ) (u v : L × Obs (Fin k)) :=
  M.kernel u.1 v.1 * (starValue h D l u.2 * starValue h D j v.2)

omit [NeZero k] in
theorem interaction_ok (hu : ∀ a i, M.kernel a i ≤ b) (h : Mark (Fin k))
    (hl : l ≤ 2*D) (hj : j ≤ 2*D) (u v : L × Obs (Fin k)) :
    M.interaction h D l j u v ∈ Set.Icc (0:ℝ) b := by
  have hp := unit_prod (star_ok h hl u.2) (star_ok h hj v.2)
  exact ⟨mul_nonneg (M.positive _ _).le hp.1,
    (mul_le_of_le_one_right (M.positive _ _).le hp.2).trans (hu _ _)⟩

omit [NeZero k] in
theorem interaction_mean (h : Mark (Fin k)) (x : Labels k L) (s : ℝ) (D l j : ℕ) :
    let P := M.freshLaw s x
    P.expect (fun u => P.expect (M.interaction h D l j u)) =
    M.prior.expect (fun a => M.prior.expect fun i =>
      M.kernel a i * ((M.fan s a x).expect (starValue h D l) * (M.fan s i x).expect (starValue h D j))) := by
  dsimp only [freshLaw]
  simp only [expect_bind,interaction]
  apply expect_congr
  intro a
  rw [swap_expect]
  simp only [expect_mul_left,expect_mul_right]

theorem mixed_edge (y : L → ℝ) (l j : ℕ) :
    mixedMoment M.edgeWeight y y l j =
      M.prior.expect (fun a => M.prior.expect fun i => M.kernel a i * (y a ^ l * y i ^ j)) := by
  simp only [mixedMoment,moment,edgeWeight,expect,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_bias (hs : 0 < s) (sm : Small (s/k) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (h : Mark (Fin k)) (x : Labels k L) (hl : l ≤ 2*D) (hj : j ≤ 2*D) :
    let P := M.freshLaw s x
    |P.expect (fun u => P.expect (M.interaction h D l j u)) -
      mixedMoment M.edgeWeight (M.posn D s h x) (M.posn D s h x) l j| ≤ 4*s^2*b^3/k := by
  have hx (a : L) (j : ℕ) (hj : j ≤ 2*D) :
      |(M.fan s a x).expect (starValue h D j) - M.posn D s h x a ^ j| ≤ 2*s^2*b^2/k := by
    rw [posn,← Real.exp_nat_mul,show (j:ℝ)*(-(Net.unit D*s*M.intensity h x a)) =
      -(j*Net.unit D*s*M.intensity h x a) by ring]
    exact M.star_pgf sm hu h (Net.level_bound hj) a x
  dsimp only
  rw [M.interaction_mean,M.mixed_edge,← expect_sub]
  apply abs_expect_le
  intro a
  rw [← expect_sub]
  apply abs_expect_le
  intro i
  rw [← mul_sub,abs_mul,abs_of_pos (M.positive _ _)]
  have hv := M.posn_unit D hs h x i
  have hy : |M.posn D s h x i ^ j| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (unit_abs hv)
  have ht := prod_close (abs_expect_le _ fun v => unit_abs (star_ok h hl v)) hy
    (hx a l hl) (hx i j hj)
  exact (mul_le_mul (hu _ _) ht (abs_nonneg _) sm.hpos.le).trans_eq (by ring)

end SBM
end Visibility
