module

public import Astra.MomentSize

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] {r C : ℝ}

def sampleConstant (q d : ℕ) (r : ℝ) := 4*∑' k, orderCost q d r k

theorem sampleConstant_nonneg (q d : ℕ) (r : ℝ) : 0 ≤ sampleConstant q d r :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by unfold orderCost; positivity)

theorem size_expectation (p : FiniteLaw X) (d : ℕ) (E : X → Evaluator L) (hr : 1 < r)
    (hd : ∀ x, Limited (E x)) (hc : 0 ≤ C)
    (hv : ∀ k f, SampleTest k f → p.expect (fun x => (E x f)^2) ≤ C*((k+1:ℕ):ℝ)^d) :
    p.expect (fun x => sizeAt r (E x)^2) ≤ sampleConstant (Fintype.card L) d r*C := by
  choose m hm using fun x => finite_pay hr.le (hd x)
  let n := Finset.univ.sup m
  apply (p.expect_mono fun x => hm x n (Finset.le_sup (f := m) (Finset.mem_univ x))).trans
  rw [expect_mul_left,expect_finset_sum _ _ (fun k x => orderPay r (E x) k)]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => order_average p d k E (r := r)
    (hv k)) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← Finset.mul_sum,sampleConstant,mul_right_comm 4 _ C,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum (Finset.range n) (fun k _ => by unfold orderCost; positivity)
    (order_series (Fintype.card L) d hr)) (show 0 ≤ 4*C by positivity)

namespace Sym
variable [Nontrivial L] (S : Sym L)
  {n : ℕ} [NeZero n] (B : Signal (Labels n L) X) (K : Law L → Law L) {t : ℝ}

theorem error_moment_bound (ht : 0 ≤ t) (d : ℕ) (hc : 0 ≤ C)
    (hv : ∀ k f, SampleTest k f → (S.model.iid n).after B.send (fun p =>
      (S.readError t K (empirical p) f)^2) ≤ C*((k+1:ℕ):ℝ)^d) :
    S.errorMoment B t K ≤ sampleConstant (Fintype.card L) d S.residualRate*C :=
  size_expectation ((S.model.iid n).output B.send) d (fun x => S.readError t K
    (empirical ((S.model.iid n).posterior B.send x))) S.residual_gt
    (fun _ => S.error_limited t K ht _) hc hv

end Sym
end Astra
