module
public import Visibility.SeriesQuadratic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

theorem gap_square (t : ℝ) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    M.gapTotal t k Q ^ 2 ≤ Fintype.card L * ∑ a, M.squareGap t a k Q := by
  rw [← joint_mean]
  apply (sq_expect_le_expect_sq _ _).trans
  unfold squareGap
  rw [← expect_fintype_sum,← expect_mul_left]
  exact expect_mono _ fun z =>
    abs_sum_bound fun a => M.listed t a Q z - M.star t a (kids Q z)

theorem sample_gap_sq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : 0 < m) (K : Labels n L → FiniteLaw Y) (k : ℕ) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (fun Q => M.gapTotal t k Q ^ 2) ≤
      4*Fintype.card L*M.scaleSum t*errorBudget t b (Fintype.card L) m n * (4*b^2)^k := by
  apply (sample_mono _ _ _ _ _ (M.gap_square t k)).trans
  rw [sample_mul,sample_sum _ _ _ _ _ hm]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => M.sample_square sm hu hm K a k)
    (Nat.cast_nonneg (Fintype.card L) : 0 ≤ (Fintype.card L:ℝ))).trans_eq
  simp only [← Finset.sum_mul,← Finset.mul_sum,scaleSum]
  ring

def rootScale (t b : ℝ) (n m : ℕ) (f : C(Msg L,ℝ)) (C : ℝ) :=
  (‖f‖+2*C)^2*(4*Fintype.card L*M.scaleSum t*errorBudget t b (Fintype.card L) m n)

/-- The conditional prediction error squared for a Lipschitz root test.
The old observation channel is unrestricted. -/
theorem birth_quadratic (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : 0 < m) (K : Labels n L → FiniteLaw Y)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
      (fun Q => (M.rootTest t f Q - M.bpValue t (emp Q) f)^2) ≤
      exp (-t)*exp (t*(4*b^2))*M.rootScale t b n m f C := by
  have ht : 0 ≤ t := by
    simpa using ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos).le
  suffices h : sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m
      (fun Q => (M.rootTest t f Q - M.bpValue t (emp Q) f)^2) ≤
      exp (-t)*exp (t*1*(4*b^2))*M.rootScale t b n m f C by simpa using h
  refine sample_series_square _ _ hm ht (F := M.rootTerm t f) (M.root_series sm hu ht f) ?_
  intro k
  have h (Q : FiniteLaw (Labels n L)) : M.rootTerm t f k Q ^ 2 ≤
      (‖f‖+2*C)^2 * M.gapTotal t k Q ^ 2 := by
    have h₁ := M.root_estimate sm hu ht f hc (le_refl (0:ℝ))
      (fun u v => by simpa using hl u v) k Q
    rw [mul_zero,add_zero] at h₁
    rw [← mul_pow]
    exact sq_le_sq.mpr (h₁.trans (le_abs_self _))
  apply (sample_mono _ _ _ _ _ h).trans
  rw [sample_mul,rootScale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (M.sample_gap_sq sm hu hm K k) (sq_nonneg _)

end SBM
end Visibility
