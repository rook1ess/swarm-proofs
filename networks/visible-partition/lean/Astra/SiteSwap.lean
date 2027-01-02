module

public import Astra.Increment

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Filter

variable {L : Type*} [Fintype L] (S : Sym L)

theorem revise_weight (x u : Msg L) (a : L) :
    S.link x u * (S.revise x u).val a = x.val a * S.row a u :=
  mul_div_cancel₀ _ (S.link_pos x u).ne'

theorem double_link (x u v : Msg L) :
    S.link x u * S.link (S.revise x u) v =
      ∑ a, x.val a * S.row a u * S.row a v := by
  rw [S.link_rows (S.revise x u),Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc,S.revise_weight]

theorem double_swap (x u v : Msg L) :
    S.link x u * S.link (S.revise x u) v =
    S.link x v * S.link (S.revise x v) u := by
  rw [double_link,double_link]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem revise_swap (x u v : Msg L) :
    S.revise (S.revise x u) v = S.revise (S.revise x v) u := by
  apply Subtype.ext; funext a
  apply mul_left_cancel₀ (mul_pos (S.link_pos x u) (S.link_pos (S.revise x u) v)).ne'
  conv => rhs; lhs; rw [S.double_swap]
  rw [mul_assoc,S.revise_weight,← mul_assoc,S.revise_weight,mul_assoc (S.link x v),S.revise_weight,
    ← mul_assoc,S.revise_weight,mul_right_comm]

def evalStep (μ : Law L) (f : C(Msg L,ℝ)) := S.iterateTest 1 μ f

theorem eval_eq (μ : Law L) (f : C(Msg L,ℝ)) (x : Msg L) :
    S.evalStep μ f x = S.probe μ x + S.transfer μ f x := by
  simp only [evalStep,iterateTest,one_smul,ContinuousMap.add_apply,ContinuousMap.coe_mk]

def twoPay (f : C(Msg L,ℝ)) (x u v : Msg L) :=
  Λ (S.link x u * S.link (S.revise x u) v) +
    S.link x u * S.link (S.revise x u) v * f (S.revise (S.revise x u) v)

theorem twoPay_symm (f : C(Msg L,ℝ)) (x u v : Msg L) :
    S.twoPay f x u v = S.twoPay f x v u := by
  rw [twoPay,twoPay,S.double_swap,S.revise_swap]

theorem twoPay_cont (f : C(Msg L,ℝ)) (x : Msg L) :
    Continuous (Function.uncurry (S.twoPay f x)) := by
  have hu : Continuous (fun z : Msg L × Msg L => (x,z.1)) := continuous_const.prodMk continuous_fst
  have hm : Continuous (fun z : Msg L × Msg L => (S.revise x z.1,z.2)) :=
    (S.revise_cont.comp hu).prodMk continuous_snd
  have h : Continuous (fun z : Msg L × Msg L => S.link x z.1 * S.link (S.revise x z.1) z.2) :=
    (S.link_cont.comp hu).mul (S.link_cont.comp hm)
  exact (((h.mul (h.log fun z => (mul_pos (S.link_pos _ _) (S.link_pos _ _)).ne')).sub h).add
    continuous_const).add (h.mul (f.continuous.comp (S.revise_cont.comp hm)))

variable [Nonempty L] {μ ν : Law L}

theorem inside_pay (hn : Centered ν) (f : C(Msg L,ℝ)) (x u : Msg L) :
    (∫ v, S.twoPay f x u v ∂ν.toMeasure) =
      Λ (S.link x u) + S.advanceTest (S.evalStep ν f) x u := by
  let r := S.revise x u
  let a := S.link x u
  have hl : Integrable (fun v => S.link r v - 1) ν.toMeasure :=
    (compact_int (S.link_cont_right r)).sub (integrable_const _)
  have he : S.twoPay f x u = fun v => Λ a + a * Λ (S.link r v) +
      a * Real.log a * (S.link r v-1) + a * S.advanceTest f r v := by
    funext v
    unfold twoPay advanceTest r a
    rw [Λ_mul (S.link_pos _ _) (S.link_pos _ _),mul_assoc (S.link x u) (S.link _ _)]
  have h₁ : Integrable (fun v => Λ a + a*Λ (S.link r v)) ν.toMeasure :=
    (integrable_const _).add ((compact_int (S.log_link_cont r)).const_mul _)
  have h₂ := hl.const_mul (a*Real.log a)
  have h₃ : Integrable (fun v => Λ a + a * Λ (S.link r v) +
      a * Real.log a * (S.link r v-1)) ν.toMeasure := h₁.add h₂
  simp only [he]
  rw [integral_add h₃ ((compact_int (S.advanceTest_right f r)).const_mul _),
    integral_add h₁ h₂,integral_add (integrable_const _)
      ((compact_int (S.log_link_cont r)).const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_sub (compact_int (S.link_cont_right r)) (integrable_const _),
    S.link_mean hn]
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero]
  rw [advanceTest,eval_eq,mul_add,← add_assoc]
  rfl

theorem eval_twice (μ : Law L) (hn : Centered ν) (f : C(Msg L,ℝ)) (x : Msg L) :
    S.evalStep μ (S.evalStep ν f) x =
      ∫ u, ∫ v, S.twoPay f x u v ∂ν.toMeasure ∂μ.toMeasure := by
  simp only [S.inside_pay hn,integral_add (compact_int (S.log_link_cont x))
    (compact_int (S.advanceTest_right (S.evalStep ν f) x))]
  exact S.eval_eq _ _ _

theorem eval_swap (hm : Centered μ) (hn : Centered ν) (f : C(Msg L,ℝ)) :
    S.evalStep μ (S.evalStep ν f) = S.evalStep ν (S.evalStep μ f) := by
  ext x
  rw [S.eval_twice μ hn,S.eval_twice ν hm,integral_integral_swap (f := S.twoPay f x)
    (compact_int (S.twoPay_cont f x))]
  exact integral_congr_ae (Eventually.of_forall fun v =>
    integral_congr_ae (Eventually.of_forall fun u => S.twoPay_symm _ _ _ _))

end Astra.Sym
