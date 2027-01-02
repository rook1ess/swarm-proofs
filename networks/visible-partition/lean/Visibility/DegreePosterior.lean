module
public import Visibility.SplitModel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] (M : Mother A) (R : Hidden A) {n : ℕ}

def score (l : ℕ) (i : A) := exp (-M.rate i) * M.w i ^ l
def partition (l : ℕ) := M.prior.expect (M.score l)

theorem partition_pos (l : ℕ) : 0 < M.partition l :=
  M.prior.expect_pos fun i => mul_pos (exp_pos _) (pow_pos (M.pos i) _)

def posterior (l : ℕ) : FiniteLaw A where
  weight i := M.prior.weight i * M.score l i / M.partition l
  nonneg i := div_nonneg (mul_nonneg (M.full i).le
    (mul_nonneg (exp_pos _).le (pow_nonneg (M.pos i).le _))) (M.partition_pos _).le
  total := by
    rw [← Finset.sum_div]
    exact div_self (M.partition_pos l).ne'

def cond (d : Profile n) := pi fun i => M.posterior (d i)
def effective (l : ℕ) := (M.posterior l).expect R.r
def localRates (n : ℕ) : Rates n := fun d i => M.effective R (d i)

theorem effective_active (l : ℕ) : active (M.effective R l) := by
  constructor
  · exact ((M.posterior l).expect_const (4/5)).symm.trans_le
      (expect_mono _ fun i => (R.valid i).1)
  exact (expect_mono _ fun i => (R.valid i).2).trans_eq (expect_const _ _)

theorem effective_weight (l : ℕ) (x : Spin) :
    (M.posterior l).expect (fun i => (ternary (R.r i)).weight x) =
      (ternary (M.effective R l)).weight x := by
  have h := M.effective_active R l
  simp only [ternary,clip_eq h.zero h.one,clip_eq (R.valid _).zero (R.valid _).one]
  split
  · exact expect_div _ _ _
  rw [expect_sub,expect_const]
  rfl

theorem collapse_weight (d : Profile n) (x : Fin n → Spin) :
    (M.cond d).expect (fun y => (pi fun i => ternary (R.r (y i))).weight x) =
      (pi fun i => ternary (M.localRates R n d i)).weight x := by
  change (M.cond d).expect (fun y => ∏ i, (ternary (R.r (y i))).weight (x i)) = _
  rw [cond,expect_pi_product _ (fun i j => (ternary (R.r j)).weight (x i))]
  exact Finset.prod_congr rfl fun i _ => M.effective_weight R _ _

theorem collapse_spin (d : Profile n) (f : (Fin n → Spin) → ℝ) :
    (M.cond d).expect (fun y => (pi fun i => ternary (R.r (y i))).expect f) =
      (pi fun i => ternary (M.localRates R n d i)).expect f := by
  change (M.cond d).expect (fun y => ∑ x, (pi fun i => ternary (R.r (y i))).weight x * f x) = _
  rw [expect_fintype_sum (M.cond d) (fun x y => (pi fun i => ternary (R.r (y i))).weight x * f x)]
  exact Finset.sum_congr rfl fun x _ => by rw [expect_mul_right,collapse_weight]

end Mother
end Visibility
