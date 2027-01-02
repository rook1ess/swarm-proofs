module
public import Visibility.BurdenTransfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def diagonalCost (t b : ℝ) :=
  M.scaleSum t * (listScale t b+t^2*(2*b)^2)

def burdenCap (t b ρ : ℝ) (q n : ℕ) (cost D : ℝ) :=
  (16*(ρ*exp (-(t*b)))*exp t * D + 109*(q:ℝ)^2*(4*cost/n))/(ρ*exp (-(t*b)))^2

def cavityCap (t b ρ : ℝ) (n : ℕ) (D : ℝ) :=
  diagonalCost M t b/n+M.scaleSum t*(Fintype.card L:ℝ)^2 *
    burdenCap t b ρ (Fintype.card L) n (diagonalCost M t b) D

theorem mean_isolated (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (K : Labels n L → FiniteLaw Z) :
    condition K (isolationCost M t) (M.iid n) ≤ 4*diagonalCost M t b/n := by
  unfold condition isolationCost
  simp only [expect_fintype_sum,replica_marginal]
  have h (a) : (M.iid n).expect (isolationLoss M t a) ≤
      4*(M.prior.weight a*exp t)^2 * (listScale t b/n+t^2*((2*b)^2/n)) := by
    apply (expect_mono _ (isolated_square M sm hu a)).trans
    rw [expect_mul_left,expect_add,expect_const,expect_mul_left]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (M.label_square hu a n) (sq_nonneg _))) (by positivity)
  apply (Finset.sum_le_sum fun a _ => h a).trans_eq
  rw [← Finset.sum_mul,← Finset.mul_sum,diagonalCost,scaleSum]
  ring

theorem mean_burden (sm : Small (t/n) b) (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (K : Labels n L → FiniteLaw Z) :
    condition K burden (M.iid n) ≤
      burdenCap t b ρ (Fintype.card L) n (diagonalCost M t b)
        (condition K (W.receive M t burden) (M.iid n)) := by
  rw [burdenCap,le_div_iff₀' (by positivity)]
  have he := expect_mono ((M.iid n).output K) fun z =>
    W.burden_transfer M sm ht hd hp hw hρ ((M.iid n).posterior K z)
  rw [expect_mul_left,expect_add,expect_mul_left,expect_mul_left] at he
  apply he.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mean_isolated M sm (fun a i => (hw a i).2) K) (by positivity))

theorem mean_post_budget (sm : Small (t/n) b) (ht : 0 ≤ t) (hd : 0 < d) (hp : 0 < ρ)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hρ : ∀ a, ρ ≤ M.prior.weight a)
    (K : Labels n L → FiniteLaw Z) :
    condition K (postBudget M t b) (M.iid n) ≤
      cavityCap M t b ρ n (condition K (W.receive M t burden) (M.iid n)) := by
  let A := burdenCap t b ρ (Fintype.card L) n (diagonalCost M t b)
    (condition K (W.receive M t burden) (M.iid n))
  have h (a : L) : condition K (pointBudget M t b a) (M.iid n) ≤
      (M.prior.weight a*exp t)^2 *
        (listScale t b/n+(t^2*((2*b)^2/n)+(Fintype.card L:ℝ)^2*A)) := by
    unfold condition pointBudget quadraticCost
    simp only [expect_mul_left,expect_add,expect_const,replica_marginal]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
      (M.label_square (fun a i => (hw a i).2) a n) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (W.mean_burden M sm ht hd hp hw hρ K) (sq_nonneg _)))
  unfold condition postBudget
  rw [expect_fintype_sum]
  apply (Finset.sum_le_sum fun a _ => h a).trans_eq
  rw [← Finset.sum_mul]
  unfold cavityCap A diagonalCost scaleSum condition
  ring

end Side
end Visibility
