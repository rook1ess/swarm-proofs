module

public import Astra.Signal

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (K : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

theorem both_posterior (y : Y) (z : Z)
    (h : (p.output (K.both R).send).weight (y,z) ≠ 0) :
    p.posterior (K.both R).send (y,z) = (p.posterior K.send y).posterior R.send z := by
  apply ext_weight
  intro x
  apply mul_left_cancel₀ h
  rw [bayes,both_output,bayes_twice,both_send]
  change _ * (_ * _) = _
  ring

theorem both_log (y : Y) (z : Z)
    (h : (p.output (K.both R).send).weight (y,z) ≠ 0) :
    (K.both R).logMix p (y,z) = K.logMix p y + R.logMix (p.posterior K.send y) z := by
  have hb : (K.both R).base.weight (y,z) ≠ 0 := by
    rw [output_eq] at h; exact left_ne_zero_of_mul h
  have he : (K.both R).mix p (y,z) =
      K.mix p y * R.mix (p.posterior K.send y) z := by
    apply mul_left_cancel₀ hb
    rw [← output_eq,both_output,K.output_eq,R.output_eq]
    change _ = K.base.weight y * R.base.weight z * _
    ring
  rw [logMix,he, Real.log_mul (K.mix_pos p y).ne' (R.mix_pos _ z).ne']
  rfl

theorem both_expect (f : Y × Z → ℝ) :
    (p.output (K.both R).send).expect f =
      (p.output K.send).expect fun y =>
        ((p.posterior K.send y).output R.send).expect fun z => f (y,z) := by
  simp only [expect,Fintype.sum_prod_type,both_output,Finset.mul_sum,mul_assoc]

theorem after_both (F : FiniteLaw X → ℝ) :
    p.after (K.both R).send F = p.after K.send (fun r => r.after R.send F) := by
  unfold after expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_assoc,← both_output]
  by_cases h : (p.output (K.both R).send).weight (y,z) = 0
  · rw [h,zero_mul,zero_mul]
  · simp only [K.both_posterior R p y z h]

theorem cost_both :
    (K.both R).cost p = K.cost p + p.after K.send R.cost := by
  let f (z : Y × Z) := K.logMix p z.1 + R.logMix (p.posterior K.send z.1) z.2
  have he : (K.both R).cost p = (p.output (K.both R).send).expect f := by
    unfold cost expect
    apply Finset.sum_congr rfl
    rintro ⟨y,z⟩ _
    by_cases h : (p.output (K.both R).send).weight (y,z) = 0
    · rw [h,zero_mul,zero_mul]
    · rw [K.both_log R p y z h]
  rw [he,both_expect]
  simp only [f,expect_add,expect_const,after,cost]

theorem cost_both_comm : (K.both R).cost p = (R.both K).cost p := by
  rw [cost_eq,cost_eq]
  simp only [both,mix,expect_bind]
  rw [swap_expect K.base R.base]
  exact expect_congr _ fun z => expect_congr _ fun y => congrArg Λ
    (expect_congr _ fun x => mul_comm _ _)

theorem cost_inc :
    K.cost p + R.cost p ≤ (K.both R).cost p := by
  rw [cost_both]
  exact add_le_add_right (R.cost_mono p K.send) _

theorem after_gain {U : Type*} [Fintype U] (B : Signal X U) :
    p.after K.send B.cost ≤ p.after (K.both R).send B.cost := by
  rw [after_both]
  exact expect_mono _ fun _ => B.cost_mono _ _

end Astra.Signal
