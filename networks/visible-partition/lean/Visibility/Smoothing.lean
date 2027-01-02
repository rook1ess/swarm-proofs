module
public import Visibility.ProbeBatch

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory Pin Astra.Binary
theorem telescope_avg {C : ℝ} (g : ℕ → ℝ) (hg : ∀ k, g k ∈ Set.Icc (0:ℝ) C)
    (r : ℕ) [NeZero r] :
    (uniform (Fin r)).expect (fun k => g (k.val+1)-g k.val) ≤ C/r := by
  rw [expect_uniform,Fintype.card_fin,← Finset.sum_range (fun k => g (k+1)-g k),
    Finset.sum_range_sub]
  exact div_le_div_of_nonneg_right ((sub_le_self _ (hg 0).1).trans (hg r).2) (Nat.cast_nonneg _)

namespace Side
variable {L : Type*} [Fintype L] [DecidableEq L] {Y Z : Type} [Fintype Y] [Fintype Z]
  (W : Side L Y) (U : Side L Z) (M : SBM L) {t b : ℝ} (m n r : ℕ)
  [NeZero m] [NeZero n] [NeZero r]

def smooth (t : ℝ) (m n r : ℕ) [NeZero n] [NeZero r] :=
  (uniform (Fin r)).expect fun k => (W.rounds U k.val).density M t m n

def rate (t : ℝ) (m n r : ℕ) [NeZero n] [NeZero r] :=
  (uniform (Fin r)).expect fun k => (W.rounds U k.val).derivative M t m n

def means (t : ℝ) (m n : ℕ) [NeZero m] [NeZero n] (k : ℕ) :=
  (W.rounds U k).meanLaw M t m n

def smoothedLaw (t : ℝ) (m n r : ℕ) [NeZero m] [NeZero n] [NeZero r] :=
  pooled (uniform (Fin r)) fun k => W.means U M t m n k.val

theorem smooth_probe (t : ℝ) (v : Msg L) :
    M.probe (W.smoothedLaw U M t m n r) v =
      (uniform (Fin r)).expect fun k => M.probe (W.means U M t m n k.val) v :=
  pooled_eval _ _ (M.log_link_cont v)

theorem smooth_H (t : ℝ) :
    M.H (W.smoothedLaw U M t m n r) ≤
      (uniform (Fin r)).expect (fun k => M.H (W.means U M t m n k.val)) := by
  apply M.pooled_H
  intro i j
  exact (le_total i.val j.val).imp (W.rounds_order U M t m n i.val j.val)
    (W.rounds_order U M t m n j.val i.val)

omit [NeZero m] in
theorem smooth_deriv (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    HasDerivAt (fun s => W.smooth U M s m n r) (W.rate U M t m n r) t :=
  expect_deriv (uniform (Fin r)) fun k => (W.rounds U k.val).density_deriv M sm hu m

theorem smooth_upper {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, U.cost u ≤ C)
    (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    W.smooth U M t m n r ≤ W.density M t m n + r*C := by
  apply le_trans _ ((uniform (Fin r)).expect_const _).le
  apply expect_mono
  intro i
  exact (W.rounds_le U M (m := m) sm h hu i.val).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hC))

end Side
end Visibility
