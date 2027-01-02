module

public import Astra.WeightedTest
public import Astra.LocalPoisson

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory Filter
variable {L : Type} [Fintype L] (S : Sym L) (μ ν : Law L)
    (f g : C(Msg L,ℝ)) (x : Msg L)

def doubleStep (u v : Msg L) := S.link x u * S.advanceTest f (S.revise x u) v

theorem doubleStep_cont : Continuous (Function.uncurry (S.doubleStep f x)) := by
  have hu : Continuous (fun z : Msg L × Msg L => (x,z.1)) := continuous_const.prodMk continuous_fst
  have hm : Continuous (fun z : Msg L × Msg L => (S.revise x z.1,z.2)) :=
    (S.revise_cont.comp hu).prodMk continuous_snd
  have hs := (S.advanceTest_cont f).comp hm
  have hh := (S.link_cont.comp hu).mul hs
  simpa only [Function.comp_def,Function.uncurry,Pi.mul_apply,doubleStep] using! hh

theorem transfer_twice :
    S.transfer μ (S.transfer ν f) x =
      ∫ u, ∫ v, S.doubleStep f x u v ∂ν.toMeasure ∂μ.toMeasure := by
  simp only [doubleStep,integral_const_mul]
  rfl

theorem transfer_swap : S.transfer μ (S.transfer ν f) = S.transfer ν (S.transfer μ f) := by
  ext x
  rw [transfer_twice,transfer_twice,integral_integral_swap (f := S.doubleStep f x)
    (compact_int (S.doubleStep_cont f x))]
  refine integral_congr_ae (Eventually.of_forall fun v =>
    integral_congr_ae (Eventually.of_forall fun u => ?_))
  simp only [doubleStep,advanceTest,← mul_assoc]
  rw [double_swap,revise_swap]

variable [Nontrivial L]

theorem transfer_dist {a : ℝ} (_ha : 0 ≤ a) (hf : ∀ u, |f u-g u| ≤ a) :
    |S.transfer μ f x-S.transfer μ g x| ≤ S.upper*a := by
  change |(∫ v, S.advanceTest f x v ∂μ.toMeasure) - ∫ v, S.advanceTest g x v ∂μ.toMeasure| ≤ _
  rw [← integral_sub (compact_int (S.advanceTest_right f x)) (compact_int (S.advanceTest_right g x)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := S.upper*a) (Eventually.of_forall fun v => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs,advanceTest,advanceTest,← mul_sub,abs_mul,abs_of_pos (S.link_pos _ _)]
  exact mul_le_mul (S.link_upper _ _) (hf _) (abs_nonneg _) (one_pos.trans_le S.upper_ge).le

theorem response_dist {a : ℝ} (ha : 0 ≤ a) (hf : ∀ u, |f u-g u| ≤ a) (k : ℕ) :
    |S.response μ f k-S.response μ g k| ≤ S.upper^k*a := by
  induction k generalizing a f g with
  | zero => rw [response_zero,response_zero,pow_zero,one_mul]; exact hf _
  | succ k ih =>
    rw [response_succ,response_succ,pow_succ,mul_assoc]
    exact ih _ _ (mul_nonneg (one_pos.trans_le S.upper_ge).le ha)
      (fun z => S.transfer_dist μ f g z ha hf)

theorem response_change {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ u, |S.transfer μ f u-S.transfer ν f u| ≤ S.upper*a) (k : ℕ) :
    |S.response μ f k-S.response ν f k| ≤ k*S.upper^k*a := by
  have hh := (one_pos.trans_le S.upper_ge).le
  induction k generalizing a f with
  | zero => simp [response_zero]
  | succ k ih =>
    rw [response_succ,response_succ,Nat.cast_succ,pow_succ]
    apply (abs_sub_le _ (S.response μ (S.transfer ν f) k) _).trans
    have hg (u : Msg L) : |S.transfer μ (S.transfer ν f) u -
        S.transfer ν (S.transfer ν f) u| ≤ S.upper*(S.upper*a) := by
      rw [transfer_swap]
      exact S.transfer_dist ν _ _ u (mul_nonneg hh ha) hf
    apply (add_le_add (S.response_dist μ _ _ (mul_nonneg hh ha) hf k)
      (ih _ (mul_nonneg hh ha) hg)).trans_eq
    ring

end Astra.Sym
