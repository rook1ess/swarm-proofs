module

public import Astra.Drift

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction

namespace FiniteLaw
variable {X Y : Type*} [Fintype X] [Fintype Y] (p : FiniteLaw X) (K : X → FiniteLaw Y)
  (F G : FiniteLaw X → ℝ) (a : ℝ)

theorem after_const : p.after K (fun _ => a) = a := expect_const _ _
theorem after_add : p.after K (fun r => F r+G r) = p.after K F + p.after K G := expect_add _ _ _
theorem after_sub : p.after K (fun r => F r-G r) = p.after K F - p.after K G := expect_sub _ _ _
theorem after_mul : p.after K (fun r => a*F r) = a*p.after K F := expect_mul_left _ _ _
theorem after_mono {F G : FiniteLaw X → ℝ} (h : ∀ r, F r ≤ G r) :
    p.after K F ≤ p.after K G := expect_mono _ fun _ => h _
theorem after_nonneg {F : FiniteLaw X → ℝ} (h : ∀ r, 0 ≤ F r) :
    0 ≤ p.after K F := expect_nonneg _ fun _ => h _

end FiniteLaw

namespace Sym
variable {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L)
  {n : ℕ} [NeZero n] (p : FiniteLaw (Labels n L)) {Y : Type*} [Fintype Y]
  (K : Labels n L → FiniteLaw Y)

def shiftCost := qreal L * (6*S.upper)/S.r^2

omit [DecidableEq L] in
theorem shiftCost_pos : 0 < S.shiftCost := by
  have := qpos L
  have := S.hr.1
  have := one_pos.trans_le S.upper_ge
  unfold shiftCost; positivity

theorem monitor_gain : p.after K S.model.monitor - S.model.monitor p ≤
    S.r^2*S.shiftCost*(p.after K (noisy S n).cost - (noisy S n).cost p) := by
  have he : S.model.monitor (n := n) = fun r => qreal L * (noisy S n).secondCost r :=
    funext (S.monitor_eq)
  rw [he,after_mul,← mul_sub,shiftCost,mul_div_cancel₀ _ (pow_pos S.hr.1 2).ne',mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((noisy S n).second_gain p K S.noisy_bound) (qpos L).le

theorem defect_gain : S.model.defect p ≤ S.shiftCost *
    (p.after (noisy S n).send (noisy S n).cost - (noisy S n).cost p) := by
  apply le_of_mul_le_mul_left _ (pow_pos S.hr.1 2)
  rw [← mul_assoc]
  apply le_trans _ (S.monitor_gain p _)
  let u := uniform (Fin n)
  let f i j := (S.model.jointMean p i j - S.model.proxy p i j)^2
  have he : S.model.defect p = u.expect (fun j => u.expect (fun i => f i j)) :=
    u.swap_expect u f
  rw [he,read_mean,← expect_mul_left,← u.expect_const (S.model.monitor p),← expect_sub]
  apply u.expect_mono
  intro j
  unfold after Model.monitor
  rw [swap_expect _ _ (fun y i => S.model.tests _ i),← expect_sub,← expect_mul_left]
  apply u.expect_mono
  intro i
  have h := p.sum_sq_control (S.readAt j) (fun a x => S.model.kernel (x i) a) id
  simp only [id_eq] at h
  rw [S.read_diff p j (fun x a => S.model.kernel (x i) a),mul_pow] at h
  exact h

def rise (p : FiniteLaw (Labels n L)) (K : Labels n L → FiniteLaw Y) :=
  p.after K (fun r => r.after (noisy S n).send (noisy S n).cost) - (noisy S n).cost p

theorem rise_ge : p.after K (noisy S n).cost - (noisy S n).cost p ≤ S.rise p K :=
  sub_le_sub (p.after_mono _ fun r => (noisy S n).cost_mono r _) le_rfl

theorem rise_nonneg : 0 ≤ S.rise p K :=
  (sub_nonneg.mpr ((noisy S n).cost_mono p K)).trans (S.rise_ge p K)

theorem rise_now :
    p.after (noisy S n).send (noisy S n).cost - (noisy S n).cost p ≤ S.rise p K := by
  rw [rise,after_comm]
  exact sub_le_sub (p.after_mono _ fun r => (noisy S n).cost_mono r _) le_rfl

theorem drift_gain :
    p.after K (S.model.drift p) ≤ 24*S.shiftCost * S.rise p K := by
  apply (p.after_mono K (S.model.drift_bound p)).trans
  simp only [after_mul,after_add,after_const,Model.shifts_change]
  have hc := S.shiftCost_pos.le
  have h₁ := (S.defect_gain p).trans (mul_le_mul_of_nonneg_left (S.rise_now p K) hc)
  have h₂ := p.after_mono K S.defect_gain
  rw [after_mul,after_sub] at h₂
  have h₃ := S.monitor_gain p K
  have hr : S.r^2 ≤ 1 := by nlinarith [S.hr.1,S.hr.2]
  have hm := sub_nonneg.mpr ((noisy S n).cost_mono p K)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hc) hm
  have hh := mul_le_mul_of_nonneg_left (S.rise_ge p K) hc
  unfold rise at *
  linarith only [h₁,h₂,h₃,h₄,hh,mul_nonneg hc hm]

end Sym
end Astra
