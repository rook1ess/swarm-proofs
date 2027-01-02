module

public import Astra.Soft

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

theorem log_lower_lip {x y l : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| / l := by
  have hd {a b : ℝ} (ha : l ≤ a) (hb : l ≤ b) :
      Real.log a-Real.log b ≤ |a-b| / l := by
    have hap := hl.trans_le ha
    have hbp := hl.trans_le hb
    rw [← Real.log_div hap.ne' hbp.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hap hbp)).trans
    rw [← div_self hbp.ne',← sub_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hbp.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hl hb)
  refine abs_le.mpr ⟨?_,hd hx hy⟩
  rw [neg_le,neg_sub,abs_sub_comm]
  exact hd hy hx

namespace Signal
variable {X Y Z U : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (K : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)
    {l h : ℝ} (hl : 0 < l) (hb : ∀ x y, K.lr x y ∈ Set.Icc l h)

theorem base_motion :
    (p.output R.send).expect (fun z => K.base.expect (fun y =>
      (K.mix (R.revise p z) y - K.mix p y)^2)) =
      p.after R.send K.secondCost - K.secondCost p := by
  rw [R.revise_after p (fun r => K.base.expect fun y => (K.mix r y-K.mix p y)^2)]
  unfold after secondCost
  rw [swap_expect _ K.base,swap_expect _ K.base,← expect_sub]
  exact K.base.expect_congr fun y => p.after_change R.send (fun x => K.lr x y)

include hl hb in
theorem sensitivity_mark :
    K.sensitivity R p ≤ (h/l^2 * (6*h))*(p.after R.send K.cost - K.cost p) := by
  let F := fun z y => (K.mix (R.revise p z) y - K.mix p y)^2
  have he x z : (K.send x).covariance (K.deltaLog R p z) (K.deltaLog R p z) ≤
      h/l^2*K.base.expect (F z) := by
    apply (covariance_le _ _ (R.logMix p z)).trans
    rw [send_expect,← expect_mul_left]
    apply K.base.expect_mono
    intro y
    rw [deltaLog,log_exchange]
    have hs := sq_le_sq.mpr ((log_lower_lip hl (K.mix_interval (R.revise p z) hb y).1
      (K.mix_interval p hb y).1).trans (le_abs_self _))
    rw [div_pow,sq_abs] at hs
    have hh := (K.pos x y).le.trans (hb x y).2
    refine (mul_le_mul (hb x y).2 hs (sq_nonneg _) hh).trans_eq ?_
    unfold F
    ring
  apply (p.expect_mono fun x => (R.send x).expect_mono (he x)).trans
  rw [← output_expect,expect_mul_left,base_motion,mul_assoc]
  have hh := p.expect_pos (fun x => K.base.expect_pos (K.pos x))
  have ht : 0 ≤ h := (hh.le.trans ((p.expect_mono fun x =>
    (K.base.expect_mono fun y => (hb x y).2).trans_eq (K.base.expect_const _)).trans_eq
      (p.expect_const _)))
  exact mul_le_mul_of_nonneg_left (K.second_gain p R.send fun x y => (hb x y).2) (by positivity)

include hl hb in
theorem soft_mark {N : Signal X U} (hg : Garbled K.send N.send) :
    N.Soft K R (h/l^2 * (6*h)) := by
  intro q
  apply (q.after_mono _ (fun r => K.sensitivity_mark R r hl hb)).trans
  rw [after_mul]
  apply mul_le_mul_of_nonneg_left _ (by rw [div_mul_eq_mul_div]; apply div_nonneg _ (sq_nonneg _); nlinarith [sq_nonneg h])
  have hd (r : FiniteLaw X) : r.after R.send K.cost - K.cost r ≤
      r.after R.send N.cost - N.cost r := by
    rw [gain_swap,gain_swap r R N]
    exact sub_le_sub (r.after_garble hg R.cost_support) le_rfl
  apply (q.after_mono _ hd).trans
  unfold span
  rw [after_sub,after_sub]
  apply sub_le_sub
  · rw [after_comm q K.send N.send]
    apply q.after_mono
    intro r
    rw [after_comm r K.send R.send]
    exact r.after_mono _ fun o => (N.cost_mono o _).trans
      (o.after_mono _ fun a => N.cost_mono a _)
  exact q.after_garble hg N.cost_support

end Signal
end Astra
