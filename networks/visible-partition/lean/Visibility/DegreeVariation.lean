module
public import Visibility.StarTally
public import Visibility.SparseVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Listing Function
variable {n : ℕ} {C : ℝ} {f : ℕ → ℝ}

def statistic (f : ℕ → ℝ) (g : Graph n) := ∑ i, f (degrees g i)

theorem Growth.update_bound (h : Growth f C) (g : Graph n) (e : Edge n)
    (i : Fin n) (a : Bool) :
    |f (degrees (update g e a) i)| ≤ 2*C*2^degrees g i := by
  apply (h _).trans
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (degree_stable g e a i))
    h.nonneg).trans_eq (by rw [pow_succ];ring)

theorem Growth.change (h : Growth f C) (g : Graph n) (e : Edge n) :
    |statistic f (update g e true)-statistic f (update g e false)| ≤
      4*C*2^degrees g e.val.1 + 4*C*2^degrees g e.val.2 := by
  let J := fun i => 4*C*2^degrees g i
  have hc := h.nonneg
  have hp (i) : 0 ≤ J i := by unfold J; positivity
  unfold statistic
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i, ((if e.val.1 = i then J i else 0) + if e.val.2 = i then J i else 0))
  · apply Finset.sum_le_sum
    intro i _
    by_cases hi : touches i e
    · have hh : |f (degrees (update g e true) i)-f (degrees (update g e false) i)| ≤ J i :=
        (abs_sub _ _).trans (by
          unfold J
          linarith only [h.update_bound g e i true,h.update_bound g e i false])
      apply hh.trans
      rcases hi with h'|h' <;> rw [ite_eq_left h'] <;> split <;> linarith [hp i]
    rw [degree_fixed hi,degree_fixed hi,sub_self,abs_zero]
    exact add_nonneg (by split <;> simp [hp]) (by split <;> simp [hp])
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq]

theorem Growth.swing_bound (h : Growth f C) (g : Graph n) (e : Edge n) :
    swing (statistic f) e g ≤
      32*C^2*(4^degrees g e.val.1 + 4^degrees g e.val.2) := by
  rw [swing,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (h.change g e) 2).trans
  have H (u v : ℝ) : (4*C*u+4*C*v)^2 ≤ 32*C^2*(u^2+v^2) := by
    linarith only [sq_nonneg (4*C*u-4*C*v)]
  apply (H _ _).trans_eq
  rw [← pow_mul,← pow_mul,mul_comm (degrees g e.val.1) 2,mul_comm (degrees g e.val.2) 2,
    pow_mul,pow_mul]
  norm_num

end DegreeTest
end Visibility
