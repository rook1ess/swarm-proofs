module

public import Astra.StarRead

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L : Type} [Fintype L] (u v z : Msg L)

def msgGap := ∑ a, |u.val a-v.val a|

theorem msgGap_nonneg : 0 ≤ msgGap u v := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem msgGap_symm : msgGap u v = msgGap v u :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem msgGap_triangle : msgGap u z ≤ msgGap u v+msgGap v z := by
  unfold msgGap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem msgGap_two : msgGap u v ≤ 2 := by
  have he a : |u.val a-v.val a| ≤ u.val a+v.val a := by
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (u.property.1 _),
      abs_of_nonneg (v.property.1 _)])
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans_eq ?_
  rw [Finset.sum_add_distrib,u.property.2,v.property.2,one_add_one_eq_two]

theorem SampleTest.lip {k : ℕ} {f : Msg L → ℝ} (hf : SampleTest k f) :
    |f u-f v| ≤ k*msgGap u v := by
  induction hf with
  | zero => simp
  | @step k g hg ih =>
    have he a : |u.val a*g a u-v.val a*g a v| ≤
        u.val a*(k*msgGap u v) + |u.val a-v.val a| := by
      rw [show u.val a*g a u-v.val a*g a v =
        u.val a*(g a u-g a v)+(u.val a-v.val a)*g a v by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (u.property.1 _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih a) (u.property.1 _))
        (mul_le_of_le_one_right (abs_nonneg _) ((hg a).bound _))
    rw [← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => he a)).trans_eq ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,u.property.2,Nat.cast_succ,add_mul,one_mul,one_mul]
    rfl

theorem msgGap_scale {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a*msgGap u v + |a-b| ≤ 3*∑ i, |a*u.val i-b*v.val i| := by
  have ht : |a-b| ≤ ∑ i, |a*u.val i-b*v.val i| := by
    apply le_trans _ (Finset.abs_sum_le_sum_abs _ _)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,u.property.2,
      v.property.2,mul_one,mul_one]
  have he i : a* |u.val i-v.val i| ≤ |a*u.val i-b*v.val i| + |a-b| * v.val i := by
    rw [← abs_of_nonneg ha,← abs_mul,abs_of_nonneg ha,mul_sub]
    apply (abs_sub_le _ (b*v.val i) _).trans
    rw [← sub_mul,abs_mul,abs_of_nonneg (v.property.1 _),abs_sub_comm b a]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,v.property.2,mul_one] at hh
  unfold msgGap
  linarith

end Astra
