module

public import Astra.MessageGap

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L Y Z : Type} [Fintype L] [Fintype Y] [Fintype Z] {k : ℕ}
    {f : Msg L → ℝ} (hf : SampleTest k f)

include hf in
theorem SampleTest.weighted_lip (u v : Msg L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a*f u-b*f v| ≤ 3*((k:ℝ)+1)*∑ i, |a*u.val i-b*v.val i| := by
  rw [show a*f u-b*f v = a*(f u-f v)+(a-b)*f v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf.lip u v) ha)
    (mul_le_of_le_one_right (abs_nonneg _) (hf.bound v))).trans
  have hh := mul_le_mul_of_nonneg_left (msgGap_scale u v ha hb)
    (show 0 ≤ (k:ℝ)+1 by positivity)
  nlinarith only [hh,mul_nonneg ha (msgGap_nonneg u v),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg (a-b))]

namespace FiniteLaw
variable (q : FiniteLaw L) (K H : L → FiniteLaw Y)

def readPay (f : Msg L → ℝ) := q.after K (fun p => f p.message)

def variation (p q : FiniteLaw Y) := ∑ y, |p.weight y-q.weight y|

include hf in
theorem read_lip :
    |q.readPay K f - q.readPay H f| ≤ 3*((k:ℝ)+1)*q.expect (fun i => variation (K i) (H i)) := by
  have he y := hf.weighted_lip (q.posterior K y).message (q.posterior H y).message
    ((q.output K).nonneg y) ((q.output H).nonneg y)
  simp only [message,bayes,← mul_sub,abs_mul,abs_of_nonneg (q.nonneg _)] at he
  unfold readPay after expect
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun y _ => he y).trans_eq
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [variation,← Finset.mul_sum]

theorem variation_bind (p : FiniteLaw Z) (r s : FiniteLaw Y) :
    variation (p.bind fun _ => r) (p.bind fun _ => s) = variation r s := by
  simp only [variation,Fintype.sum_prod_type,FiniteLaw.bind,← mul_sub,abs_mul,
    abs_of_nonneg (p.nonneg _),← Finset.mul_sum,← Finset.sum_mul,p.total,one_mul]

end FiniteLaw
namespace Signal
variable {X : Type} [Fintype X] (R : Signal X Y) (p : FiniteLaw X)

theorem variation_chi :
    variation (p.output R.send) R.base ≤ Real.sqrt (R.chi p) := by
  have he y : |(p.output R.send).weight y-R.base.weight y| =
      R.base.weight y * |R.mix p y-1| := by
    rw [output_eq,← abs_of_nonneg (R.base.nonneg y),← abs_mul,abs_of_nonneg (R.base.nonneg y),
      mul_sub,mul_one]
  simp only [variation,he]
  exact R.base.absolute_second (fun y => R.mix p y-1)

end Signal
end Astra
