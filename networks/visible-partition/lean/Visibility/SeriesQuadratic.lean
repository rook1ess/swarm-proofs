module
public import Visibility.OldQuadratic
public import Visibility.OldShift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

theorem sample_series_square (P : FiniteLaw (Labels n L))
    (K : Labels n L → FiniteLaw Y) (hm : 0 < m) (ht : 0 ≤ t)
    {F : ℕ → Eval (Labels n L)} {G : Eval (Labels n L)} {R : ℝ}
    (hs : ∀ Q, HasSum (fun k => pois t k * F k Q) (G Q))
    (hle : ∀ k, sample (uniform (Fin n)) (labelsAt n) P K m (fun Q => F k Q ^ 2) ≤ R*(4*b^2)^k) :
    sample (uniform (Fin n)) (labelsAt n) P K m (fun Q => G Q ^ 2) ≤
      exp (-t)*exp (t*1*(4*b^2))*R := by
  let H := fun k Q => pois t k * (2*G Q*F k Q - G Q ^ 2)
  have he (Q) : HasSum (fun k => H k Q) (G Q ^ 2) := by
    convert ((hs Q).mul_left (2*G Q)).sub ((pois_total t).mul_right (G Q ^ 2)) using 1
    · funext k; unfold H; ring
    · ring
  refine sample_series_le _ _ _ hm he (quadratic_majorant t b 1 R) ?_
  intro k
  simp only [H,one_pow,mul_one,sample_mul]
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg ht k)
  apply le_trans _ (hle k)
  exact sample_mono _ _ _ _ _ fun Q => by linarith only [sq_nonneg (F k Q-G Q)]

def moveRisk (t : ℝ) (Q : FiniteLaw (Labels n L)) :=
  (M.birth t Q).expect fun y =>
    moveCost (uniform (Fin n)) (labelsAt n) Q (Q.posterior (M.updateOld t) y) ^ 2

theorem move_risk_bound (t : ℝ) (Q : FiniteLaw (Labels n L)) :
    M.moveRisk t Q ≤ (Fintype.card L:ℝ) * ∑ l, M.oldRisk t l Q := by
  unfold moveRisk oldRisk oldMean
  rw [← expect_fintype_sum,← expect_mul_left]
  apply expect_mono
  intro y
  rw [← expect_fintype_sum,← expect_mul_left]
  apply (sq_expect_le_expect_sq _ _).trans
  exact expect_mono _ fun i => abs_sum_bound (fun l => M.oldDelta t l Q y i)

theorem sample_move_risk (sm : Small (t/n) b) (hb : 1 ≤ b) {d : ℝ} (hd : 0 < d)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (hm : 0 < m)
    (K : Labels n L → FiniteLaw Y) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.moveRisk t) ≤
    (Fintype.card L:ℝ)^2 *
      (exp (-t)*exp (t*d⁻¹*(4*b^2)) * (exp (t*b)*M.oldScale t b n m)) := by
  apply (sample_mono _ _ _ _ _ (M.move_risk_bound t)).trans
  rw [sample_mul,sample_sum _ _ _ _ _ hm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Finset.sum_le_sum fun l _ => M.old_risk sm hb hd hw hm K l).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end SBM
end Visibility
