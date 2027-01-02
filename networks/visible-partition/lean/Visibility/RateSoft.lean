module
public import Visibility.RateKernel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Visibility

/-!
Increments of a bounded increasing function under small translations, averaged
against the two-sided exponential law, in terms of its variance.
-/
namespace Rate
open MeasureTheory Filter Topology Real

theorem exp_diff (x : ℝ) : |exp x-1| ≤ |x| * exp |x| := by
  have h₁ := add_one_le_exp x
  have h₂ := add_one_le_exp (-x)
  have hp := exp_pos x
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (by linarith only [h₁,h])]
    have h₃ : (1-x)*exp x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show 1-x ≤ exp (-x) by linarith only [h₂]) hp.le
      rwa [← exp_add,neg_add_cancel,exp_zero] at this
    linarith only [h₃]
  · have h₃ : exp x ≤ 1 := exp_le_one_iff.mpr h
    rw [abs_of_nonpos h,abs_of_nonpos (by linarith only [h₃])]
    have h₄ : 1 ≤ exp (-x) := one_le_exp (by linarith only [h])
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₄ (neg_nonneg.mpr h)]

/-- A bounded continuous observable whose distance from a constant is small on average. -/
structure Spread (F : ℝ → ℝ) (c B Y : ℝ) : Prop where
  cont : Continuous F
  bound : ∀ y, |F y-c| ≤ B
  pos : 0 < Y
  square : ∫ y, (F y-c)^2 ∂soft ≤ Y^2

namespace Spread
variable {F : ℝ → ℝ} {c B Y : ℝ}

theorem nonneg (h : Spread F c B Y) : 0 ≤ B := (abs_nonneg _).trans (h.bound 0)

theorem weight_int (h : Spread F c B Y) {j : ℝ} (hj : |j| ≤ 5) :
    Integrable (fun y => (F y-c)*exp (j*y)) soft := by
  apply soft_growth (g := fun y => (F y-c)*exp (j*y)) (C := B)
    ((h.cont.sub continuous_const).mul (by fun_prop))
  intro y
  rw [abs_mul,abs_of_pos (exp_pos _)]
  have := exp_growth hj y
  rw [one_mul] at this
  exact mul_le_mul (h.bound y) this (exp_pos _).le h.nonneg

theorem bounded_int {g : ℝ → ℝ} (hg : Continuous g) {A : ℝ} (h : ∀ y, |g y| ≤ A) :
    Integrable g soft :=
  Integrable.of_bound hg.aestronglyMeasurable A
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs];exact h y)

theorem square_int (h : Spread F c B Y) : Integrable (fun y => (F y-c)^2) soft := by
  apply bounded_int (g := fun y => (F y-c)^2) ((h.cont.sub continuous_const).pow 2) (A := B^2)
  intro y
  rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.bound y) 2

def firstCost (j : ℝ) := (1+moment (2*j))/2

/-- The weighted first moment of the deviation. -/
theorem first (h : Spread F c B Y) {j : ℝ} (hj : |j| ≤ 2) :
    ∫ y, |(F y-c)*exp (j*y)| ∂soft ≤ firstCost j*Y := by
  have hj' : |2*j| ≤ 5 := by
    rw [abs_mul,abs_two]
    linarith only [hj]
  have h₁ : ∀ y, |(F y-c)*exp (j*y)| ≤ (F y-c)^2*(1/(2*Y))+exp (2*j*y)*(Y/2) := by
    intro y
    have hp := h.pos
    rw [abs_mul,abs_of_pos (exp_pos _)]
    have he : exp (2*j*y) = exp (j*y)^2 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have hq : (F y-c)^2 = |F y-c|^2 := (sq_abs _).symm
    rw [he,hq]
    have hs := sq_nonneg (|F y-c|-Y*exp (j*y))
    have hx : |F y-c|^2*(1/(2*Y))+exp (j*y)^2*(Y/2)-|F y-c| * exp (j*y) =
        (|F y-c|-Y*exp (j*y))^2/(2*Y) := by
      field_simp
      ring
    have hz : 0 ≤ (|F y-c|-Y*exp (j*y))^2/(2*Y) := by positivity
    linarith only [hx,hz]
  have h₂ := (h.square_int.mul_const (1/(2*Y))).add ((exp_soft hj').mul_const (Y/2))
  have h₃ : ∫ y, |(F y-c)*exp (j*y)| ∂soft ≤
      ∫ y, ((F y-c)^2*(1/(2*Y))+exp (2*j*y)*(Y/2)) ∂soft :=
    integral_mono (h.weight_int (hj.trans (by norm_num))).abs h₂ h₁
  apply h₃.trans
  rw [integral_add (h.square_int.mul_const _) ((exp_soft hj').mul_const _),integral_mul_const,
    integral_mul_const]
  have hp := h.pos
  have h₄ : (∫ y, (F y-c)^2 ∂soft)*(1/(2*Y)) ≤ Y/2 := by
    calc
      _ ≤ Y^2*(1/(2*Y)) := mul_le_mul_of_nonneg_right h.square (by positivity)
      _ = Y/2 := by field_simp
  change _+moment (2*j)*(Y/2) ≤ _
  unfold firstCost
  linarith only [h₄]

theorem first_pos (j : ℝ) (hj : |j| ≤ 2) : 0 < firstCost j := by
  have hj' : |2*j| ≤ 5 := by
    rw [abs_mul,abs_two]
    linarith only [hj]
  have := moment_pos (2*j) hj'
  unfold firstCost
  positivity

theorem shifted (F : ℝ → ℝ) (c j σ : ℝ) :
    (fun y => (F (y+σ)-c)*exp (j*y)) =
      fun y => exp (-(j*σ))*((F (y+σ)-c)*exp (j*(y+σ))) := by
  funext y
  have he : exp (j*y) = exp (-(j*σ))*exp (j*(y+σ)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  ring

theorem shifted_int (h : Spread F c B Y) {j : ℝ} (hj : |j| ≤ 5) (σ : ℝ) :
    Integrable (fun y => (F (y+σ)-c)*exp (j*y)) soft := by
  rw [shifted]
  exact (shift_int (h.weight_int hj) σ).const_mul _

def shiftCost (j : ℝ) := (2*exp 2*exp 6+6*exp 6)*firstCost j

theorem shift_pos (j : ℝ) (hj : |j| ≤ 2) : 0 < shiftCost j := by
  have := first_pos j hj
  unfold shiftCost
  positivity

/-- One translation. -/
theorem shift_one (h : Spread F c B Y) {j σ : ℝ} (hj : |j| ≤ 2) (hσ : |σ| ≤ 1) :
    |(∫ y, (F (y+σ)-c)*exp (j*y) ∂soft)-∫ y, (F y-c)*exp (j*y) ∂soft| ≤
      shiftCost j*|σ| * Y := by
  have hj' := hj.trans (show (2:ℝ) ≤ 5 by norm_num)
  let g := fun y => (F y-c)*exp (j*y)
  have hg : Integrable g soft := h.weight_int hj'
  have h₀ : ∫ y, |g y| ∂soft ≤ firstCost j*Y := h.first hj
  have hn : 0 ≤ ∫ y, |g y| ∂soft := integral_nonneg fun _ => abs_nonneg _
  rw [shifted,integral_const_mul]
  change |exp (-(j*σ))*(∫ y, g (y+σ) ∂soft)-∫ y, g y ∂soft| ≤ _
  have h₁ : |exp (-(j*σ))-1| ≤ 2*exp 2*|σ| := by
    apply (exp_diff _).trans
    rw [abs_neg,abs_mul]
    have h₂ : |j| * |σ| ≤ 2*|σ| := mul_le_mul_of_nonneg_right hj (abs_nonneg _)
    have h₃ : exp (|j| * |σ|) ≤ exp 2 := exp_le_exp.mpr (h₂.trans (by linarith only [hσ]))
    calc
      _ ≤ 2*|σ| * exp 2 := mul_le_mul h₂ h₃ (exp_pos _).le (by positivity)
      _ = _ := by ring
  have h₂ : |∫ y, g (y+σ) ∂soft| ≤ exp 6*∫ y, |g y| ∂soft :=
    abs_integral_le_integral_abs.trans (shift_abs hg hσ)
  have h₃ := (shift_diff hg σ).trans (mul_le_mul_of_nonneg_right (shift_cost hσ) hn)
  have he : exp (-(j*σ))*(∫ y, g (y+σ) ∂soft)-∫ y, g y ∂soft =
      (exp (-(j*σ))-1)*(∫ y, g (y+σ) ∂soft)+
        ((∫ y, g (y+σ) ∂soft)-∫ y, g y ∂soft) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  have h₅ : 0 ≤ (2*exp 2*exp 6+6*exp 6)*|σ| := by positivity
  have h₆ := mul_le_mul_of_nonneg_left h₀ h₅
  unfold shiftCost
  linarith only [h₃,h₄,h₆]

theorem shift_two (h : Spread F c B Y) {j σ τ : ℝ} (hj : |j| ≤ 2) (hσ : |σ| ≤ 1)
    (hτ : |τ| ≤ 1) :
    |(∫ y, (F (y+σ)-c)*exp (j*y) ∂soft)-∫ y, (F (y+τ)-c)*exp (j*y) ∂soft| ≤
      shiftCost j*(|σ|+|τ|)*Y := by
  have h₁ := h.shift_one hj hσ
  have h₂ := h.shift_one hj hτ
  rw [abs_sub_comm] at h₂
  apply (abs_sub_le _ (∫ y, (F y-c)*exp (j*y) ∂soft) _).trans
  linarith only [h₁,h₂]

/-- Increments between two translations have small averages. -/
theorem increment (h : Spread F c B Y) {j σ τ : ℝ} (hj : |j| ≤ 2) (hσ : |σ| ≤ 1)
    (hτ : |τ| ≤ 1) :
    ∫ y, (F (y+σ)-F (y+τ))*exp (j*y) ∂soft ≤ shiftCost j*(|σ|+|τ|)*Y := by
  have hj' := hj.trans (show (2:ℝ) ≤ 5 by norm_num)
  have h₁ := (le_abs_self _).trans (h.shift_two hj hσ hτ)
  rw [← integral_sub (h.shifted_int hj' σ) (h.shifted_int hj' τ)] at h₁
  apply le_trans (le_of_eq _) h₁
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  ring

theorem signed_gap {a b : ℝ} (h : b ≤ a) : (a-b)^2 ≤ 2*(a*|a|-b*|b|) := by
  rcases le_total 0 b with hb|hb
  · have ha := hb.trans h
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr h),sq_nonneg (a-b)]
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]
    nlinarith only [sq_nonneg (a+b)]
  · rw [abs_of_nonpos ha,abs_of_nonpos hb]
    nlinarith only [mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr h),sq_nonneg (a-b)]

def squareCost := 12*exp 6

/-- Squares of the increments of an increasing observable gain one power of
the translation. -/
theorem increment_square (h : Spread F c B Y) (hm : Monotone F) {σ τ : ℝ} (hσ : |σ| ≤ 1)
    (hτ : |τ| ≤ 1) (hst : τ ≤ σ) :
    ∫ y, (F (y+σ)-F (y+τ))^2 ∂soft ≤ squareCost*(|σ|+|τ|)*Y^2 := by
  let g := fun y => (F y-c)*|F y-c|
  have hc : Continuous g := (h.cont.sub continuous_const).mul (h.cont.sub continuous_const).abs
  have hg : Integrable g soft := by
    apply bounded_int hc (A := B*B)
    intro y
    rw [abs_mul,abs_abs]
    exact mul_le_mul (h.bound y) (h.bound y) (abs_nonneg _) h.nonneg
  have he : ∫ y, |g y| ∂soft = ∫ y, (F y-c)^2 ∂soft := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change abs ((F y-c) * |F y-c|) = (F y-c)^2
    rw [abs_mul,abs_abs,← sq,sq_abs]
  have hn : 0 ≤ ∫ y, |g y| ∂soft := integral_nonneg fun _ => abs_nonneg _
  have h₁ := (shift_diff hg σ).trans (mul_le_mul_of_nonneg_right (shift_cost hσ) hn)
  have h₂ := (shift_diff hg τ).trans (mul_le_mul_of_nonneg_right (shift_cost hτ) hn)
  rw [he] at h₁ h₂
  have hcσ : Continuous fun y => F (y+σ) := h.cont.comp (continuous_id.add continuous_const)
  have hcτ : Continuous fun y => F (y+τ) := h.cont.comp (continuous_id.add continuous_const)
  have hi : Integrable (fun y => (F (y+σ)-F (y+τ))^2) soft := by
    apply bounded_int (g := fun y => (F (y+σ)-F (y+τ))^2) ((hcσ.sub hcτ).pow 2) (A := (2*B)^2)
    intro y
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have e₁ := abs_le.mp (h.bound (y+σ))
    have e₂ := abs_le.mp (h.bound (y+τ))
    rw [abs_le]
    constructor <;> linarith only [e₁.1,e₁.2,e₂.1,e₂.2]
  have h₃ := integral_mono hi (((shift_int hg σ).sub (shift_int hg τ)).const_mul 2) fun y => by
    have hh := signed_gap (a := F (y+σ)-c) (b := F (y+τ)-c)
      (sub_le_sub_right (hm (by linarith only [hst])) c)
    rw [sub_sub_sub_cancel_right] at hh
    exact hh
  apply h₃.trans
  rw [integral_const_mul,integral_sub' (shift_int hg σ) (shift_int hg τ)]
  have e₁ := abs_le.mp h₁
  have e₂ := abs_le.mp h₂
  have hs := h.square
  have h₄ : 0 ≤ 6*exp 6*(|σ|+|τ|) := by positivity
  have h₅ := mul_le_mul_of_nonneg_left hs h₄
  unfold squareCost
  linarith only [e₁.2,e₂.1,h₅]

/-- The average of the derivative, without integration by parts. -/
theorem slope (h : Spread F c B Y) {F' : ℝ → ℝ} (hd : ∀ y, HasDerivAt F (F' y) y)
    (_hc : Continuous F') (hn : ∀ y, 0 ≤ F' y) {A : ℝ} (hA : ∀ y, F' y ≤ A*exp y) :
    ∫ y, F' y*exp (-1*y) ∂soft ≤ shiftCost (-1)*Y := by
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have hδ (k) : 0 < δ k := by unfold δ;positivity
  have hδ' (k) : δ k ≤ 1 := by
    unfold δ
    rw [div_le_one (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hA₀ : 0 ≤ A := by
    have := (hn 0).trans (hA 0)
    rwa [exp_zero,mul_one] at this
  let q := fun (k : ℕ) (y : ℝ) => (F (y+δ k)-F y)/δ k*exp (-1*y)
  have hq (k) : Continuous (q k) :=
    (((h.cont.comp (continuous_id.add continuous_const)).sub h.cont).div_const _).mul (by fun_prop)
  have hb (k) (y) : ‖q k y‖ ≤ A*exp 1 := by
    obtain ⟨ξ,hξ,he⟩ := exists_hasDerivAt_eq_slope F F' (show y < y+δ k by linarith only [hδ k])
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    rw [add_sub_cancel_left] at he
    change ‖(F (y+δ k)-F y)/δ k*exp (-1*y)‖ ≤ _
    rw [← he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn ξ),abs_of_pos (exp_pos _)]
    have h₁ : F' ξ ≤ A*exp (y+1) := (hA ξ).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [hξ.2,hδ' k])) hA₀)
    apply (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  have hlim : Tendsto (fun k => ∫ y, q k y ∂soft) atTop (𝓝 (∫ y, F' y*exp (-1*y) ∂soft)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => A*exp 1)
      (fun k => (hq k).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall (hb k))
    refine Eventually.of_forall fun y => ?_
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (hd y)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => (hδ k).ne'⟩)
    have hh := hs.mul_const (exp (-1*y))
    refine hh.congr fun k => ?_
    change (1/((k:ℝ)+1))⁻¹*(F (y+1/((k:ℝ)+1))-F y)*exp (-1*y) =
      (F (y+1/((k:ℝ)+1))-F y)/(1/((k:ℝ)+1))*exp (-1*y)
    ring
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun k => ?_
  have hk := h.increment (j := -1) (σ := δ k) (τ := 0) (by norm_num)
    (by rw [abs_of_pos (hδ k)];exact hδ' k) (by norm_num)
  rw [abs_zero,add_zero,abs_of_pos (hδ k)] at hk
  simp only [add_zero] at hk
  have he : ∫ y, q k y ∂soft = (∫ y, (F (y+δ k)-F y)*exp (-1*y) ∂soft)/δ k := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (F (y+δ k)-F y)/δ k*exp (-1*y) = _
    ring
  rw [he,div_le_iff₀ (hδ k)]
  linarith only [hk]

end Spread
end Rate
end Visibility
