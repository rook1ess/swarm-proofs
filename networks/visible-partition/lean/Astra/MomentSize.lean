module

public import Astra.Histogram

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X]
    {r C : ℝ} {D : Evaluator L}

def orderPay (r : ℝ) (D : Evaluator L) (k : ℕ) :=
  (Fintype.card (Histogram L k):ℝ)*(∑ h : Histogram L k, (D (histTest h))^2)/(r^2)^k

theorem pay_nonneg (r : ℝ) (D : Evaluator L) (k : ℕ) : 0 ≤ orderPay r D k := by
  unfold orderPay; positivity

theorem finite_pay (hr : 1 ≤ r) (hd : Limited D) :
    ∃ m : ℕ, ∀ n ≥ m, sizeAt r D ^ 2 ≤
      4*∑ k ∈ Finset.range n, orderPay r D k := by
  have hn := hd.size_nonneg hr
  rcases hn.eq_or_lt with hz|hz
  · refine ⟨0,fun n _ => ?_⟩
    rw [← hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => pay_nonneg _ _ _)
  have h : ¬ SampleBound D (sizeAt r D/2) r :=
    fun h => (half_lt_self hz).not_ge h.size_le
  unfold SampleBound at h
  push Not at h
  obtain ⟨k,f,hf,h⟩ := h
  refine ⟨k+1,fun n he => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := orderPay r D) (fun i _ => pay_nonneg _ _ i)
      (Finset.mem_range.mpr he)) (by norm_num : (0:ℝ) ≤ 4))
  unfold orderPay
  have hh := pow_le_pow_left₀ (show 0 ≤ sizeAt r D/2*r^k by positivity) h.le 2
  rw [sq_abs] at hh
  have hu := hh.trans (hist_square hd.1 hf)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),← pow_mul,mul_comm 2 k,pow_mul]
  rw [mul_pow,div_pow] at hu
  linarith only [hu]

def orderCost (q d : ℕ) (r : ℝ) (k : ℕ) :=
  ((k+1:ℕ):ℝ)^(2*q+d)/(r^2)^k

theorem order_series (q d : ℕ) (hr : 1 < r) : Summable (orderCost q d r) := by
  have hp : ‖(r^2)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hh := summable_pow_mul_geometric_of_norm_lt_one (2*q+d) hp
  have hu := ((summable_nat_add_iff 1).mpr hh).mul_right (r^2)
  convert hu using 1
  ext k
  unfold orderCost
  rw [pow_succ ((r^2)⁻¹) k,mul_assoc,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one,inv_pow,div_eq_mul_inv]

theorem order_average (p : FiniteLaw X) (d k : ℕ) (E : X → Evaluator L)
    (hv : ∀ f, SampleTest k f → p.expect (fun x => (E x f)^2) ≤ C*((k+1:ℕ):ℝ)^d) :
    p.expect (fun x => orderPay r (E x) k) ≤ C*orderCost (Fintype.card L) d r k := by
  unfold orderPay orderCost
  rw [expect_div,expect_mul_left,expect_fintype_sum _ (fun h x => (E x (histTest h))^2),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun h _ => hv _ (hist_sample h))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card (Histogram L k)))).trans_eq
  rw [show Fintype.card (Histogram L k) = (k+1)^Fintype.card L by
    simp [Histogram],Nat.cast_pow,pow_add,mul_comm 2 _,pow_mul]
  ring

end Astra
