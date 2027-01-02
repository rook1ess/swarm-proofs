module
public import Visibility.TagInjection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def tagSquare (t : ℝ) (a l : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :=
  (positions n k).expect fun z => (uniform (Fin n)).expect fun i => M.injection t a l Q z i ^ 2

theorem inject_square (sm : Small (t/n) b) (hb : 1 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a l : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    M.tagSquare t a l k Q ≤
    8*b^2*(M.prior.weight a*exp t)^2*(4*b^2)^k*(listScale t b/n+M.quadraticCost t a Q) := by
  have ht : 0 ≤ t := by
    simpa using ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos).le
  let c := M.prior.weight a*exp t
  let G := Pin.marked (labelsAt n) Q (score l) (M.aProd a k n) Finset.univ
  have hc : |M.prior.weight a*exp (-t*(M.degree a-1))| ≤ c := by
    rw [abs_of_pos (mul_pos (M.full _) (exp_pos _))]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith [mul_nonneg ht (M.degree_pos a).le])) (M.prior.nonneg a)
  have h (z : Fin k → Fin n) (i : Fin n) : M.injection t a l Q z i ^ 2 ≤
      2*M.injectionGap t a l Q z i ^ 2 + 2*c^2*G z i ^ 2 := by
    rw [M.injection_split];exact Pin.add_square hc
  have h₁ (i : Fin n) (s) : |score l i s| ≤ b := by
    unfold score;split
    · simpa using hb
    · simpa using sm.hpos.le
  have h₂ (j i s) : |M.aProd a k n j i s| ≤ b :=
    (abs_of_pos (M.positive a s)).le.trans (hu _ _)
  have he := marked_square (uniform (Fin n)) (labelsAt n) Q sm.hpos.le h₁ h₂ Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at he
  apply (expect_mono _ (fun z => expect_mono _ (h z))).trans
  simp only [expect_add,expect_mul_left]
  apply (add_le_add (mul_le_mul_of_nonneg_left (M.injection_gap_sq sm hu a l k Q) two_pos.le)
    (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*c^2 by positivity))).trans
  have hd := dependence_nonneg (uniform (Fin n)) (labelsAt n) Q
  have hq := expect_nonneg Q fun x => sq_nonneg (M.labelErr a x)
  have hs : 0 ≤ listScale t b := by unfold listScale;positivity
  have h₃ := le_mul_of_one_le_left (by positivity :
    0 ≤ 8*(M.prior.weight a*exp t)^2*(4*b^2)^k*
      (listScale t b/n+t^2*Q.expect (fun x => M.labelErr a x ^ 2)))
    (one_le_pow₀ hb (n := 2))
  have h₄ : 0 ≤ b^2*c^2*(4*b^2)^k*(Fintype.card L:ℝ)^2*
      dependence (uniform (Fin n)) (labelsAt n) Q := by positivity
  unfold c at h₄ ⊢
  unfold quadraticCost
  linarith only [h₃,h₄]

theorem sample_tag (sm : Small (t/n) b) (hb : 1 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : 0 < m) (K : Labels n L → FiniteLaw Y) (a l : L) (k : ℕ) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.tagSquare t a l k) ≤
    8*b^2*(M.prior.weight a*exp t)^2*(4*b^2)^k*errorBudget t b (Fintype.card L) m n := by
  apply (sample_mono _ _ _ _ _ (fun Q => M.inject_square sm hb hu a l k Q)).trans
  rw [sample_mul,sample_add,Pin.sample_const _ _ _ _ hm]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (M.sample_quadratic hu hm K a t))
    (by positivity)

end SBM
end Visibility
