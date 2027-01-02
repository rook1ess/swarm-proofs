module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Visibility

/-!
Average over a multiplicative factor with a two-sided exponential law. The
density changes by a bounded factor under translations, which turns the
variation of a monotone function into its variance.
-/
namespace Rate
open MeasureTheory Filter Topology Real

def dens (y : ℝ) := 3*exp (-(6*|y|))

theorem dens_pos (y : ℝ) : 0 < dens y := by unfold dens;positivity

theorem dens_cont : Continuous dens := by unfold dens;fun_prop

theorem exp_abs_int {c : ℝ} (hc : 0 < c) : Integrable fun y : ℝ => exp (-(c*|y|)) := by
  rw [← integrableOn_univ,← Set.Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun y hy => ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos hy]
    congr 1
    ring
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun (fun y hy => ?_)
      measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hy]
    congr 1
    ring

theorem dens_total : ∫ y, dens y = 1 := by
  have h : ∫ y : ℝ, dens |y| = 2*∫ y in Set.Ioi (0:ℝ), dens y := integral_comp_abs
  have he : (fun y : ℝ => dens |y|) = dens := by
    funext y
    unfold dens
    rw [abs_abs]
  rw [he] at h
  rw [h]
  have h₁ : ∫ y in Set.Ioi (0:ℝ), dens y = ∫ y in Set.Ioi (0:ℝ), 3*exp (-6*y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    unfold dens
    rw [abs_of_pos hy]
    congr 2
    ring
  rw [h₁,integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-6:ℝ) < 0)]
  norm_num

/-- The law of the logarithmic factor. -/
def soft : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (dens y)

theorem dens_meas : Measurable fun y => ENNReal.ofReal (dens y) :=
  dens_cont.measurable.ennreal_ofReal

theorem soft_eval (g : ℝ → ℝ) : ∫ y, g y ∂soft = ∫ y, g y*dens y := by
  unfold soft
  rw [integral_withDensity_eq_integral_toReal_smul dens_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (dens_pos y).le,smul_eq_mul,mul_comm]

theorem soft_iff (g : ℝ → ℝ) : Integrable g soft ↔ Integrable fun y => g y*dens y := by
  unfold soft
  rw [integrable_withDensity_iff dens_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun y => g y*(ENNReal.ofReal (dens y)).toReal) = fun y => g y*dens y := by
    funext y
    rw [ENNReal.toReal_ofReal (dens_pos y).le]
  rw [he]

instance soft_probability : IsProbabilityMeasure soft := by
  rw [isProbabilityMeasure_iff]
  unfold soft
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun y => (dens_pos y).le),
    dens_total,ENNReal.ofReal_one]
  unfold dens
  exact (exp_abs_int (by norm_num : (0:ℝ) < 6)).const_mul 3

/-- Integrability for continuous functions of moderate growth. -/
theorem soft_growth {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (h : ∀ y, |g y| ≤ C*exp (5*|y|)) : Integrable g soft := by
  rw [soft_iff]
  refine ((exp_abs_int (by norm_num : (0:ℝ) < 1)).const_mul (3*C)).mono'
    (hg.mul dens_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (dens_pos y)]
  apply (mul_le_mul_of_nonneg_right (h y) (dens_pos y).le).trans_eq
  unfold dens
  have he : exp (5*|y|)*exp (-(6*|y|)) = exp (-(1*|y|)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← he]
  ring

theorem exp_growth {k : ℝ} (hk : |k| ≤ 5) (y : ℝ) : exp (k*y) ≤ 1*exp (5*|y|) := by
  rw [one_mul]
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

theorem exp_soft {k : ℝ} (hk : |k| ≤ 5) : Integrable (fun y => exp (k*y)) soft := by
  apply soft_growth (by fun_prop) (C := 1)
  intro y
  rw [abs_of_pos (exp_pos _)]
  exact exp_growth hk y

def moment (k : ℝ) := ∫ y, exp (k*y) ∂soft

theorem moment_pos (k : ℝ) (hk : |k| ≤ 5) : 0 < moment k :=
  integral_exp_pos (exp_soft hk)

/-! Translations. -/

theorem dens_shift (x σ : ℝ) : dens (x-σ) ≤ exp (6*|σ|)*dens x := by
  unfold dens
  have h : exp (-(6*|x-σ|)) ≤ exp (6*|σ|)*exp (-(6*|x|)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have := abs_sub_abs_le_abs_sub x σ
    linarith only [this]
  linarith only [h]

theorem dens_change (x σ : ℝ) : |dens (x-σ)-dens x| ≤ (exp (6*|σ|)-1)*dens x := by
  have h₁ := dens_shift x σ
  have h₂ := dens_shift (x-σ) (-σ)
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at h₂
  have hp := dens_pos x
  have he : 1 ≤ exp (6*|σ|) := one_le_exp (by positivity)
  have h₃ : (2-exp (6*|σ|))*dens x ≤ dens (x-σ) := by
    have hq : 0 < exp (6*|σ|) := exp_pos _
    have h₄ : dens x/exp (6*|σ|) ≤ dens (x-σ) := by
      rw [div_le_iff₀ hq,mul_comm]
      exact h₂
    apply le_trans _ h₄
    rw [le_div_iff₀ hq]
    nlinarith only [sq_nonneg (exp (6*|σ|)-1),hp]
  rw [abs_le]
  constructor <;> linarith only [h₁,h₃]

theorem shift_eval (g : ℝ → ℝ) (σ : ℝ) :
    ∫ y, g (y+σ) ∂soft = ∫ x, g x*dens (x-σ) := by
  rw [soft_eval,← integral_add_right_eq_self (fun x => g x*dens (x-σ)) σ]
  simp only [add_sub_cancel_right]

theorem dens_shift_int {g : ℝ → ℝ} (hg : Integrable g soft) (σ : ℝ) :
    Integrable fun x => g x*dens (x-σ) := by
  rw [soft_iff] at hg
  have hm : AEStronglyMeasurable (fun x => g x*dens (x-σ)) volume := by
    have h₁ : (fun x => g x*dens (x-σ)) = fun x => g x*dens x*(dens (x-σ)/dens x) := by
      funext x
      have := (dens_pos x).ne'
      field_simp
    rw [h₁]
    apply hg.aestronglyMeasurable.mul
    exact ((dens_cont.comp (continuous_id.sub continuous_const)).div dens_cont
      fun x => (dens_pos x).ne').aestronglyMeasurable
  refine (hg.abs.const_mul (exp (6*|σ|))).mono' hm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (dens_pos _),abs_of_pos (dens_pos _)]
  calc
    _ ≤ |g x| * (exp (6*|σ|)*dens x) := mul_le_mul_of_nonneg_left (dens_shift x σ) (abs_nonneg _)
    _ = _ := by ring

theorem shift_int {g : ℝ → ℝ} (hg : Integrable g soft) (σ : ℝ) :
    Integrable (fun y => g (y+σ)) soft := by
  rw [soft_iff]
  have h := (dens_shift_int hg σ).comp_add_right σ
  simpa only [add_sub_cancel_right] using h

/-- Translation changes an average by the average of the absolute value. -/
theorem shift_diff {g : ℝ → ℝ} (hg : Integrable g soft) (σ : ℝ) :
    |(∫ y, g (y+σ) ∂soft)-∫ y, g y ∂soft| ≤ (exp (6*|σ|)-1)*∫ y, |g y| ∂soft := by
  have h₁ := dens_shift_int hg σ
  have h₂ := (soft_iff g).mp hg
  have h₃ := (soft_iff _).mp hg.abs
  rw [shift_eval,soft_eval,soft_eval,← integral_sub h₁ h₂,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (h₁.sub h₂).abs (h₃.const_mul _)
  intro x
  change |g x*dens (x-σ)-g x*dens x| ≤ _
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ |g x| * ((exp (6*|σ|)-1)*dens x) :=
      mul_le_mul_of_nonneg_left (dens_change x σ) (abs_nonneg _)
    _ = _ := by ring

theorem shift_cost {σ : ℝ} (hσ : |σ| ≤ 1) : exp (6*|σ|)-1 ≤ 6*exp 6*|σ| := by
  have h₀ := abs_nonneg σ
  have h := add_one_le_exp (-(6*|σ|))
  have hp : 0 < exp (6*|σ|) := exp_pos _
  have h₁ : 1-6*|σ| ≤ (exp (6*|σ|))⁻¹ := by rw [← exp_neg];linarith only [h]
  have h₂ : (1-6*|σ|)*exp (6*|σ|) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h₁ hp.le
    rwa [inv_mul_cancel₀ hp.ne'] at this
  have h₃ : exp (6*|σ|) ≤ exp 6 := exp_le_exp.mpr (by linarith only [hσ])
  nlinarith only [h₂,mul_le_mul_of_nonneg_left h₃ h₀]

theorem shift_abs {g : ℝ → ℝ} (hg : Integrable g soft) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∫ y, |g (y+σ)| ∂soft ≤ exp 6*∫ y, |g y| ∂soft := by
  have h := (abs_le.mp (shift_diff hg.abs σ)).2
  have hn : 0 ≤ ∫ y, |g y| ∂soft := integral_nonneg fun _ => abs_nonneg _
  simp only [abs_abs] at h
  have h₃ : exp (6*|σ|) ≤ exp 6 := exp_le_exp.mpr (by linarith only [hσ])
  have h₄ := mul_le_mul_of_nonneg_right h₃ hn
  linarith only [h,h₄]

end Rate
end Visibility
