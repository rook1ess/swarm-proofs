module
public import Visibility.RateScalar

@[expose] public section
noncomputable section
namespace Visibility

/-!
The window estimates at a contact: one value of the field for the first price,
an average over fields for the second price. Both are bounded by the same
expression in the strength and the spread.
-/
namespace Rate
open MeasureTheory Filter Topology Real

def window (v₁ v₂ : ℝ → ℝ) (n z s : ℝ) :=
  √((1+v₂ z)/n)+((v₁ (z+s)-v₁ (z-s))^2+(s+(v₁ (z+s)-v₁ (z-s)))/(n*s^2))

section
variable {q h x y γ : ℝ}

theorem burden_mono (hq : 0 < q) (hh : 0 < h) (hγ : 0 < γ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    burden q h x γ ≤ burden q h y γ := by
  have h₁ : √(1+x/h) ≤ √(1+y/h) :=
    sqrt_le_sqrt (add_le_add le_rfl (div_le_div_of_nonneg_right hxy hh.le))
  have h₂ := pow_le_pow_left₀ hx hxy 2
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ q^4 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hγ.le
  have h₅ : q^8*x/(γ*h^2) ≤ q^8*y/(γ*h^2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by positivity)) (by positivity)
  unfold burden
  linarith only [h₃,h₄,h₅]

theorem burden_nonneg (hq : 0 < q) (hh : 0 < h) (hγ : 0 < γ) (hy : 0 ≤ y) :
    0 ≤ burden q h y γ := by
  unfold burden
  positivity

theorem root_scale {c : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : √(1+c*x) ≤ (1+c)*√(1+x) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith only [hc,hx,mul_nonneg hc hx,mul_nonneg (mul_nonneg hc hc) hx,sq_nonneg c]
end

section
variable {v v₁ v₂ : ℝ → ℝ} {B : ℝ} {h c Bc Y q n γ : ℝ}

def tailCost := 4*Spread.squareCost+4*Spread.shiftCost (-2)+moment (-1)+(2+Spread.shiftCost (-1))

theorem curve_mean (p : Price v v₁ v₂ B) (hh : 0 < h)
    (s : Spread (fun y => v₁ (h*exp y)) c Bc Y) :
    Integrable (fun y => v₂ (h*exp y)) soft ∧
      ∫ y, v₂ (h*exp y) ∂soft ≤ Spread.shiftCost (-1)*(Y/h) := by
  obtain ⟨A,hA⟩ := p.finite
  have hz (y : ℝ) : 0 ≤ h*exp y := by positivity
  have hc : Continuous fun y => v₂ (h*exp y) := p.cont.comp (by fun_prop)
  have hi : Integrable (fun y => v₂ (h*exp y)) soft := by
    apply Spread.bounded_int hc (A := A)
    intro y
    rw [abs_of_nonneg (p.curve _ (hz y))]
    exact hA _ (hz y)
  refine ⟨hi,?_⟩
  have hd (y : ℝ) : HasDerivAt (fun y => v₁ (h*exp y)) (v₂ (h*exp y)*(h*exp y)) y := by
    have h₁ := (p.second _ (hz y)).comp y ((hasDerivAt_exp y).const_mul h)
    exact h₁
  have hs := s.slope hd (hc.mul (by fun_prop))
    (fun y => mul_nonneg (p.curve _ (hz y)) (hz y)) (A := A*h) (fun y => by
      have := mul_le_mul_of_nonneg_right (hA _ (hz y)) (hz y)
      linarith only [this])
  have he : ∫ y, v₂ (h*exp y)*(h*exp y)*exp (-1*y) ∂soft = h*∫ y, v₂ (h*exp y) ∂soft := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have : exp y*exp (-1*y) = 1 := by
      rw [← exp_add,show y+-1*y = 0 by ring,exp_zero]
    linear_combination (v₂ (h*exp y)*h)*this
  rw [he] at hs
  rw [← mul_div_assoc,le_div_iff₀ hh]
  linarith only [hs]

theorem gap_shift (v₁ : ℝ → ℝ) (h y : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1/2) :
    v₁ (h*exp y+γ*(h*exp y))-v₁ (h*exp y-γ*(h*exp y)) =
      (fun y => v₁ (h*exp y)) (y+log (1+γ))-(fun y => v₁ (h*exp y)) (y+log (1-γ)) := by
  have g₁ : 0 < 1+γ := by linarith only [hγ]
  have g₂ : 0 < 1-γ := by linarith only [hγ']
  dsimp only
  rw [exp_add,exp_add,exp_log g₁,exp_log g₂]
  congr 2 <;> ring

/-- The average of the window estimates of the second price. -/
theorem average_window (p : Price v v₁ v₂ B) (hh : 0 < h)
    (s : Spread (fun y => v₁ (h*exp y)) c Bc Y) (hq : 0 < q) (hn : 0 < n) (hn' : 1/n ≤ q^8)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/2) :
    Integrable (fun y => window v₁ v₂ n (h*exp y) (γ*(h*exp y))) soft ∧
      ∫ y, window v₁ v₂ n (h*exp y) (γ*(h*exp y)) ∂soft ≤ tailCost*burden q h Y γ := by
  have hY := s.pos
  have g₁ : 0 < 1+γ := by linarith only [hγ]
  have g₂ : 0 < 1-γ := by linarith only [hγ']
  obtain ⟨l₁,l₂⟩ := log_range hγ hγ'
  have l₁' : |log (1+γ)| ≤ 1 := l₁.trans (by linarith only [hγ'])
  have l₂' : |log (1-γ)| ≤ 1 := l₂.trans (by linarith only [hγ'])
  have hl : log (1-γ) ≤ log (1+γ) := log_le_log g₂ (by linarith only [hγ])
  let F := fun y => v₁ (h*exp y)
  let G := fun y => F (y+log (1+γ))-F (y+log (1-γ))
  have hz (y : ℝ) : 0 ≤ h*exp y := by positivity
  have hm : Monotone F := fun a b hab =>
    p.mono (hz a) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hab) hh.le)
  have hG₀ (y : ℝ) : 0 ≤ G y := sub_nonneg.mpr (hm (by linarith only [hl]))
  have hG (y : ℝ) : v₁ (h*exp y+γ*(h*exp y))-v₁ (h*exp y-γ*(h*exp y)) = G y :=
    gap_shift v₁ h y hγ hγ'
  have hGc : Continuous G := (s.cont.comp (continuous_id.add continuous_const)).sub
    (s.cont.comp (continuous_id.add continuous_const))
  have hGb (y : ℝ) : |G y| ≤ 2*Bc := by
    have e₁ := abs_le.mp (s.bound (y+log (1+γ)))
    have e₂ := abs_le.mp (s.bound (y+log (1-γ)))
    rw [abs_le]
    change -(2*Bc) ≤ F _-F _ ∧ F _-F _ ≤ 2*Bc
    change -Bc ≤ F _-c ∧ F _-c ≤ Bc at e₁ e₂
    constructor <;> linarith only [e₁.1,e₁.2,e₂.1,e₂.2]
  obtain ⟨hi₂,hm₂⟩ := curve_mean p hh s
  let S := Spread.shiftCost (-1)
  have hS : 0 < S := Spread.shift_pos (-1) (by norm_num)
  let ρ := √(1+Y/h)
  have hρ : 0 < ρ := sqrt_pos.mpr (by positivity)
  have hρ' : ρ^2 = 1+Y/h := sq_sqrt (by positivity)
  -- the four parts of the window
  let f₁ := fun y : ℝ => q^4/2*(ρ+(1+v₂ (h*exp y))/ρ)
  let f₂ := fun y : ℝ => G y^2
  let f₃ := fun y : ℝ => q^8/(γ*h)*exp (-1*y)
  let f₄ := fun y : ℝ => q^8/(γ^2*h^2)*(G y*exp (-2*y))
  have i₁ : Integrable f₁ soft :=
    ((integrable_const ρ).add (((integrable_const 1).add hi₂).div_const ρ)).const_mul _
  have i₂ : Integrable f₂ soft := by
    apply Spread.bounded_int (g := f₂) (hGc.pow 2) (A := (2*Bc)^2)
    intro y
    change |G y^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hGb y) 2
  have i₃ : Integrable f₃ soft := (exp_soft (by norm_num)).const_mul _
  have i₄ : Integrable f₄ soft := by
    apply Integrable.const_mul
    apply soft_growth (g := fun y => G y*exp (-2*y)) (hGc.mul (by fun_prop)) (C := 2*Bc)
    intro y
    rw [abs_mul,abs_of_pos (exp_pos _)]
    have e₁ : exp (-2*y) ≤ exp (5*|y|) :=
      (exp_growth (k := -2) (by norm_num) y).trans_eq (one_mul _)
    exact mul_le_mul (hGb y) e₁ (exp_pos _).le ((abs_nonneg _).trans (hGb y))
  have hle (y : ℝ) : window v₁ v₂ n (h*exp y) (γ*(h*exp y)) ≤ f₁ y+(f₂ y+(f₃ y+f₄ y)) := by
    have hcv := p.curve _ (hz y)
    have he₀ := exp_pos y
    unfold window
    rw [hG y]
    have w₁ : √((1+v₂ (h*exp y))/n) ≤ f₁ y := by
      have e₁ : √((1+v₂ (h*exp y))/n) ≤ q^4*√(1+v₂ (h*exp y)) := by
        rw [div_eq_mul_one_div,sqrt_mul (by positivity),mul_comm]
        apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
        rw [show q^4 = √((q^4)^2) from (sqrt_sq (by positivity)).symm]
        exact sqrt_le_sqrt (hn'.trans_eq (by ring))
      apply e₁.trans
      change _ ≤ q^4/2*(ρ+(1+v₂ (h*exp y))/ρ)
      let w := √(1+v₂ (h*exp y))
      have hw : w^2 = 1+v₂ (h*exp y) := sq_sqrt (by positivity)
      have e₂ : 2*w ≤ ρ+(1+v₂ (h*exp y))/ρ := by
        rw [← hw]
        have : ρ+w^2/ρ-2*w = (ρ-w)^2/ρ := by
          field_simp
          ring
        have := (show 0 ≤ (ρ-w)^2/ρ by positivity)
        linarith only [‹ρ+w^2/ρ-2*w = (ρ-w)^2/ρ›,this]
      have := mul_le_mul_of_nonneg_left e₂ (show 0 ≤ q^4/2 by positivity)
      change q^4*w ≤ _
      linarith only [this]
    have w₂ : (γ*(h*exp y)+G y)/(n*(γ*(h*exp y))^2) ≤ f₃ y+f₄ y := by
      have e₁ : (γ*(h*exp y)+G y)/(n*(γ*(h*exp y))^2) =
          1/n*(1/(γ*h)*exp (-1*y)+1/(γ^2*h^2)*(G y*exp (-2*y))) := by
        have e₂ : exp (-1*y) = (exp y)⁻¹ := by rw [← exp_neg];congr 1;ring
        have e₃ : exp (-2*y) = ((exp y)⁻¹)^2 := by
          rw [← exp_neg,← exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [e₂,e₃]
        field_simp
      rw [e₁]
      have e₂ : 0 ≤ 1/(γ*h)*exp (-1*y)+1/(γ^2*h^2)*(G y*exp (-2*y)) := by
        have := hG₀ y
        positivity
      apply (mul_le_mul_of_nonneg_right hn' e₂).trans_eq
      change _ = q^8/(γ*h)*exp (-1*y)+q^8/(γ^2*h^2)*(G y*exp (-2*y))
      ring
    change √((1+v₂ (h*exp y))/n)+(G y^2+_) ≤ f₁ y+(G y^2+_)
    linarith only [w₁,w₂]
  have hfi := i₁.add (i₂.add (i₃.add i₄))
  have hwc : AEStronglyMeasurable (fun y => window v₁ v₂ n (h*exp y) (γ*(h*exp y))) soft := by
    have e₁ : (fun y => window v₁ v₂ n (h*exp y) (γ*(h*exp y))) = fun y =>
        √((1+v₂ (h*exp y))/n)+(G y^2+(γ*(h*exp y)+G y)/(n*(γ*(h*exp y))^2)) := by
      funext y
      unfold window
      rw [hG y]
    rw [e₁]
    have hc₂ : Continuous fun y => v₂ (h*exp y) := p.cont.comp (by fun_prop)
    have hx : Continuous fun y : ℝ => γ*(h*exp y) := by fun_prop
    exact (((continuous_const.add hc₂).div_const n).sqrt.add ((hGc.pow 2).add
      ((hx.add hGc).div (continuous_const.mul (hx.pow 2)) fun y =>
        ne_of_gt (by positivity : 0 < n*(γ*(h*exp y))^2)))).aestronglyMeasurable
  have hn₀ (y : ℝ) : 0 ≤ window v₁ v₂ n (h*exp y) (γ*(h*exp y)) := by
    unfold window
    rw [hG y]
    have := hG₀ y
    positivity
  have hint : Integrable (fun y => window v₁ v₂ n (h*exp y) (γ*(h*exp y))) soft :=
    hfi.mono' hwc (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn₀ y)]
      exact hle y)
  refine ⟨hint,?_⟩
  apply (integral_mono hint hfi hle).trans
  have s₁ : ∫ y, f₁ y ∂soft ≤ (2+S)*(q^4*ρ) := by
    change ∫ y, q^4/2*(ρ+(1+v₂ (h*exp y))/ρ) ∂soft ≤ _
    have i₅ : Integrable (fun y => 1+v₂ (h*exp y)) soft := (integrable_const 1).add hi₂
    rw [integral_const_mul,integral_add (integrable_const ρ) (i₅.div_const ρ),integral_div,
      integral_add (integrable_const 1) hi₂]
    simp only [integral_const,probReal_univ,one_smul]
    have e₁ : (1+∫ y, v₂ (h*exp y) ∂soft)/ρ ≤ (1+S)*ρ := by
      rw [div_le_iff₀ hρ,mul_assoc,← sq,hρ']
      have := mul_nonneg hS.le (show 0 ≤ Y/h by positivity)
      nlinarith only [hm₂,hS,this,show 0 ≤ Y/h by positivity]
    have := mul_le_mul_of_nonneg_left e₁ (show 0 ≤ q^4/2 by positivity)
    have hp : 0 ≤ q^4*ρ*(2+S)/2 := by positivity
    linarith only [this,hp]
  have s₂ : ∫ y, f₂ y ∂soft ≤ 4*Spread.squareCost*(γ*Y^2) := by
    have := s.increment_square hm l₁' l₂' hl
    apply this.trans
    have hc : 0 ≤ Spread.squareCost*Y^2 := by unfold Spread.squareCost;positivity
    have := mul_le_mul_of_nonneg_left (add_le_add l₁ l₂) hc
    linarith only [this]
  have s₃ : ∫ y, f₃ y ∂soft = moment (-1)*(q^8/(γ*h)) := by
    change ∫ y, q^8/(γ*h)*exp (-1*y) ∂soft = _
    rw [integral_const_mul,mul_comm]
    rfl
  have s₄ : ∫ y, f₄ y ∂soft ≤ 4*Spread.shiftCost (-2)*(q^8*Y/(γ*h^2)) := by
    change ∫ y, q^8/(γ^2*h^2)*(G y*exp (-2*y)) ∂soft ≤ _
    rw [integral_const_mul]
    have hc := Spread.shift_pos (-2) (by norm_num)
    have e₁ := s.increment (j := -2) (by norm_num) l₁' l₂'
    have e₂ : Spread.shiftCost (-2)*(|log (1+γ)|+|log (1-γ)|)*Y ≤
        Spread.shiftCost (-2)*(4*γ)*Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [l₁,l₂]) hc.le) hY.le
    have := mul_le_mul_of_nonneg_left (e₁.trans e₂) (show 0 ≤ q^8/(γ^2*h^2) by positivity)
    apply this.trans_eq
    field_simp
  rw [integral_add' i₁ (i₂.add (i₃.add i₄)),integral_add' i₂ (i₃.add i₄),integral_add' i₃ i₄,s₃]
  have b₁ : 0 ≤ q^4*ρ := by positivity
  have b₂ : 0 ≤ γ*Y^2 := by positivity
  have b₃ : 0 ≤ q^8/(γ*h) := by positivity
  have b₄ : 0 ≤ q^8*Y/(γ*h^2) := by positivity
  have c₁ : 0 < Spread.squareCost := by unfold Spread.squareCost;positivity
  have c₂ := Spread.shift_pos (-2) (by norm_num)
  have c₃ := moment_pos (-1) (by norm_num)
  have t₀ : ∀ {a b : ℝ}, a ≤ tailCost → 0 ≤ b → a*b ≤ tailCost*b :=
    fun ha hb => mul_le_mul_of_nonneg_right ha hb
  have t₁ := t₀ (a := 2+S) (by unfold tailCost;linarith only [c₁,c₂,c₃]) b₁
  have t₂ := t₀ (a := 4*Spread.squareCost) (by unfold tailCost;linarith only [hS,c₂,c₃]) b₂
  have t₃ := t₀ (a := moment (-1)) (by unfold tailCost;linarith only [c₁,c₂,hS]) b₃
  have t₄ := t₀ (a := 4*Spread.shiftCost (-2)) (by unfold tailCost;linarith only [c₁,c₃,hS]) b₄
  have he : tailCost*burden q h Y γ = tailCost*(q^4*ρ)+tailCost*(γ*Y^2)+
      tailCost*(q^8/(γ*h))+tailCost*(q^8*Y/(γ*h^2)) := by
    unfold burden
    ring
  rw [he]
  linarith only [s₁,s₂,s₄,t₁,t₂,t₃,t₄]
end

end Rate
end Visibility
