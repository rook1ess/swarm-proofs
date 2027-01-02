module

public import Astra.DriftGain

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

namespace Signal
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (K : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

/-- A version of the posterior valid also at null base symbols. -/
def revise (y : Y) : FiniteLaw X where
  weight x := p.weight x * K.lr x y / K.mix p y
  nonneg x := div_nonneg (mul_nonneg (p.nonneg x) (K.pos x y).le) (K.mix_pos _ _).le
  total := by rw [← Finset.sum_div]; exact div_self (K.mix_pos _ _).ne'

theorem revise_eq (y : Y) (h : (p.output K.send).weight y ≠ 0) :
    K.revise p y = p.posterior K.send y := by
  apply ext_weight
  intro x
  apply mul_left_cancel₀ h
  rw [bayes,K.output_eq]
  change _ * (_*_ / K.mix p y) = _ * (_ * _)
  have := K.mix_pos p y
  field_simp

theorem revise_mean (F : FiniteLaw X → Y → ℝ) :
    (p.output K.send).expect (fun y => F (K.revise p y) y) =
      (p.output K.send).expect (fun y => F (p.posterior K.send y) y) := by
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (p.output K.send).weight y = 0
  · rw [h,zero_mul,zero_mul]
  · simp only [revise_eq _ _ _ h]

theorem revise_after (F : FiniteLaw X → ℝ) :
    (p.output K.send).expect (fun y => F (K.revise p y)) = p.after K.send F :=
  K.revise_mean p (fun r _ => F r)

theorem revise_disint (F : FiniteLaw X → X → ℝ) :
    p.after K.send (fun r => r.expect (F r)) =
    p.expect (fun x => (K.send x).expect fun y => F (K.revise p y) x) := by
  rw [← p.disintegrate K.send (fun x y => F (K.revise p y) x)]
  unfold after expect
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : (p.output K.send).weight y = 0
  · rw [h,zero_mul,zero_mul]
  · simp only [revise_eq _ _ _ h]

theorem revise_mix (y : Y) (z : Z) :
    (K.both R).mix p (y,z) = K.mix p y * R.mix (K.revise p y) z := by
  simp only [mix,expect,revise,both,div_mul_eq_mul_div,← Finset.sum_div,mul_assoc]
  exact (mul_div_cancel₀ _ (K.mix_pos p y).ne').symm

theorem revise_both (y : Y) (z : Z) :
    (K.both R).revise p (y,z) = R.revise (K.revise p y) z := by
  apply ext_weight
  intro x
  simp only [revise,revise_mix,div_mul_eq_mul_div]
  change _ * (_ * _) / _ = _
  ring

theorem revise_swap (y : Y) (z : Z) :
    R.revise (K.revise p y) z = K.revise (R.revise p z) y := by
  rw [← revise_both,← revise_both]
  apply ext_weight
  intro x
  simp only [revise,mix,both,mul_comm (K.lr _ _) (R.lr _ _)]

theorem revise_log (y : Y) (z : Z) :
    R.logMix (K.revise p y) z = (K.both R).logMix p (y,z) - K.logMix p y := by
  rw [logMix,logMix,logMix,revise_mix,Real.log_mul (K.mix_pos p y).ne' (R.mix_pos _ _).ne',
    add_sub_cancel_left]

theorem log_exchange (y : Y) (z : Z) :
    R.logMix (K.revise p y) z - R.logMix p z =
    K.logMix (R.revise p z) y - K.logMix p y := by
  have h : (K.both R).logMix p (y,z) = (R.both K).logMix p (z,y) := by
    simp only [logMix,mix,both,mul_comm (K.lr _ _) (R.lr _ _)]
  rw [revise_log,revise_log,h]
  ring

end Signal
end Astra
