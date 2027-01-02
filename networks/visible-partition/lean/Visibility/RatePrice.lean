module
public import Visibility.RateSoft
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Visibility

/-!
A convex price on the positive half-line and its average over a random factor.
At a contact in the strength of the field, the increments of the slopes are
controlled by the spread of the averaged slope.
-/
namespace Rate
open MeasureTheory Filter Topology Real

structure Price (v v₁ v₂ : ℝ → ℝ) (B : ℝ) : Prop where
  first : ∀ z, 0 ≤ z → HasDerivAt v (v₁ z) z
  second : ∀ z, 0 ≤ z → HasDerivAt v₁ (v₂ z) z
  curve : ∀ z, 0 ≤ z → 0 ≤ v₂ z
  low : ∀ z, 0 ≤ z → 0 ≤ v₁ z
  high : ∀ z, 0 ≤ z → v₁ z ≤ B
  cont : Continuous v₂
  finite : ∃ A, ∀ z, 0 ≤ z → v₂ z ≤ A

namespace Price
variable {v v₁ v₂ : ℝ → ℝ} {B : ℝ}

theorem nonneg (p : Price v v₁ v₂ B) : 0 ≤ B := (p.low 0 le_rfl).trans (p.high 0 le_rfl)

theorem mono (p : Price v v₁ v₂ B) {a c : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) : v₁ a ≤ v₁ c := by
  rcases hc.eq_or_lt with h|h
  · rw [h]
  obtain ⟨ξ,hξ,he⟩ := exists_hasDerivAt_eq_slope v₁ v₂ h
    (fun x hx => (p.second x (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => p.second x (ha.trans hx.1.le))
  have h₁ := p.curve ξ (ha.trans hξ.1.le)
  rw [he] at h₁
  have h₂ := (div_nonneg_iff.mp h₁).resolve_right (fun h₃ => by linarith only [h₃.2,h])
  linarith only [h₂.1]

/-- The tangent at one point lies below the graph. -/
theorem tangent (p : Price v v₁ v₂ B) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    v c+v₁ c*(a-c) ≤ v a := by
  rcases lt_trichotomy a c with h|h|h
  · obtain ⟨ξ,hξ,he⟩ := exists_hasDerivAt_eq_slope v v₁ h
      (fun x hx => (p.first x (ha.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => p.first x (ha.trans hx.1.le))
    have h₁ := p.mono (ha.trans hξ.1.le) hξ.2.le
    have h₀ : 0 < c-a := sub_pos.mpr h
    rw [he,div_le_iff₀ h₀] at h₁
    linarith only [h₁]
  · rw [h,sub_self,mul_zero,add_zero]
  · obtain ⟨ξ,hξ,he⟩ := exists_hasDerivAt_eq_slope v v₁ h
      (fun x hx => (p.first x (hc.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => p.first x (hc.trans hx.1.le))
    have h₁ := p.mono hc hξ.1.le
    have h₀ : 0 < a-c := sub_pos.mpr h
    rw [he,le_div_iff₀ h₀] at h₁
    linarith only [h₁]

theorem growth (p : Price v v₁ v₂ B) {z : ℝ} (hz : 0 ≤ z) : |v z| ≤ |v 0|+B*z := by
  have h₁ := p.tangent hz le_rfl
  have h₂ := p.tangent le_rfl hz
  have h₃ := mul_le_mul_of_nonneg_right (p.high z hz) hz
  have h₄ := mul_nonneg (p.low 0 le_rfl) hz
  have h₅ := mul_nonneg p.nonneg hz
  have h₆ := abs_le.mp (le_refl |v 0|)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆.1,h₆.2]

theorem along (p : Price v v₁ v₂ B) {h : ℝ} (hh : 0 ≤ h) :
    Continuous fun y => v (h*exp y) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp (f := fun y => h*exp y)
    (p.first _ (by positivity)).continuousAt (by fun_prop)

theorem slope_along (p : Price v v₁ v₂ B) {h : ℝ} (hh : 0 ≤ h) :
    Continuous fun y => v₁ (h*exp y) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp (f := fun y => h*exp y)
    (p.second _ (by positivity)).continuousAt (by fun_prop)

theorem value_int (p : Price v v₁ v₂ B) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (fun y => v (h*exp y)) soft := by
  apply soft_growth (p.along hh) (C := |v 0|+B*h)
  intro y
  apply (p.growth (by positivity)).trans
  have h₁ : exp y ≤ exp (5*|y|) := by
    have := exp_growth (k := 1) (by norm_num) y
    rwa [one_mul,one_mul] at this
  have h₂ : 1 ≤ exp (5*|y|) := one_le_exp (by positivity)
  have hB := p.nonneg
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hB hh)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (v 0))
  linarith only [h₃,h₄]

/-- The averaged price. -/
def _root_.Visibility.Rate.avg (v : ℝ → ℝ) (h : ℝ) := ∫ y, v (h*exp y) ∂soft

theorem slope_bound (p : Price v v₁ v₂ B) {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    |v₁ (h*exp y)| ≤ B := by
  have hz : 0 ≤ h*exp y := by positivity
  rw [abs_of_nonneg (p.low _ hz)]
  exact p.high _ hz

theorem scaled (h σ y : ℝ) : h*exp σ*exp y = h*exp (y+σ) := by
  rw [exp_add]
  ring

/-- Change of the averaged price when the strength is multiplied by a factor. -/
theorem avg_step (p : Price v v₁ v₂ B) {h : ℝ} (hh : 0 ≤ h) (σ : ℝ) :
    avg v (h*exp σ)-avg v h ≤
      h*(exp σ-1)*∫ y, v₁ (h*exp (y+σ))*exp (1*y) ∂soft := by
  have hσ : 0 ≤ h*exp σ := by positivity
  have hc : Continuous fun y => v₁ (h*exp (y+σ)) :=
    (p.slope_along hh).comp (continuous_id.add continuous_const)
  have hi : Integrable (fun y => v₁ (h*exp (y+σ))*exp (1*y)) soft := by
    apply soft_growth (g := fun y => v₁ (h*exp (y+σ))*exp (1*y)) (hc.mul (by fun_prop)) (C := B)
    intro y
    rw [abs_mul,abs_of_pos (exp_pos _)]
    have h₁ : exp (1*y) ≤ exp (5*|y|) :=
      (exp_growth (k := 1) (by norm_num) y).trans_eq (one_mul _)
    exact mul_le_mul (p.slope_bound hh _) h₁ (exp_pos _).le p.nonneg
  unfold avg
  rw [← integral_sub (p.value_int hσ) (p.value_int hh),← integral_const_mul]
  apply integral_mono ((p.value_int hσ).sub (p.value_int hh)) (hi.const_mul _)
  intro y
  have hq : 0 ≤ h*exp (y+σ) := by positivity
  have hq' : 0 ≤ h*exp y := by positivity
  have h₁ := p.tangent hq' hq
  have he : h*exp y-h*exp (y+σ) = -(h*(exp σ-1)*exp y) := by
    rw [exp_add]
    ring
  rw [he] at h₁
  change v (h*exp σ*exp y)-v (h*exp y) ≤ h*(exp σ-1)*(v₁ (h*exp (y+σ))*exp (1*y))
  rw [scaled,one_mul]
  linarith only [h₁]

theorem split_slope (_p : Price v v₁ v₂ B) {h : ℝ} (_hh : 0 ≤ h) {c Bc Y : ℝ}
    (s : Spread (fun y => v₁ (h*exp y)) c Bc Y) (σ : ℝ) :
    ∫ y, v₁ (h*exp (y+σ))*exp (1*y) ∂soft =
      (∫ y, (v₁ (h*exp (y+σ))-c)*exp (1*y) ∂soft)+c*moment 1 := by
  have h₁ := s.shifted_int (j := 1) (by norm_num) σ
  have h₂ := (exp_soft (k := 1) (by norm_num)).const_mul c
  unfold moment
  rw [← integral_const_mul,← integral_add h₁ h₂]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  ring

end Price

/-! Conditions at a contact. -/

section
variable {u u₁ u₂ v v₁ v₂ : ℝ → ℝ} {A B : ℝ} {R : ℝ → ℝ} {h C₃ c Bc Y : ℝ}

/-- The part of the contact functional that depends on the strength. -/
def profile (u v R : ℝ → ℝ) (C₃ h : ℝ) := u (moment 1*h)-avg v h+R h-C₃*h^2

def slopeCost := Spread.firstCost 1+Spread.shiftCost 1

theorem slopeCost_pos : 0 < slopeCost :=
  add_pos (Spread.first_pos 1 (by norm_num)) (Spread.shift_pos 1 (by norm_num))

theorem centred_bound (s : Spread (fun y => v₁ (h*exp y)) c Bc Y) {σ : ℝ} (hσ : |σ| ≤ 1) :
    |∫ y, (v₁ (h*exp (y+σ))-c)*exp (1*y) ∂soft| ≤ slopeCost*Y := by
  have h₁ := s.shift_one (j := 1) (by norm_num) hσ
  have h₂ : |∫ y, (v₁ (h*exp y)-c)*exp (1*y) ∂soft| ≤ Spread.firstCost 1*Y :=
    abs_integral_le_integral_abs.trans (s.first (by norm_num))
  have hp := Spread.shift_pos 1 (by norm_num)
  have hY := s.pos
  have h₃ : Spread.shiftCost 1*|σ| * Y ≤ Spread.shiftCost 1*Y := by
    apply mul_le_mul_of_nonneg_right _ hY.le
    exact mul_le_of_le_one_right hp.le hσ
  have h₄ := abs_sub_abs_le_abs_sub (∫ y, (v₁ (h*exp (y+σ))-c)*exp (1*y) ∂soft)
    (∫ y, (v₁ (h*exp y)-c)*exp (1*y) ∂soft)
  unfold slopeCost
  linarith only [h₁,h₂,h₃,h₄]

/-- Doubling the strength: the reward is paid by the difference of the slopes. -/
theorem double_step (pu : Price u u₁ u₂ A) (pv : Price v v₁ v₂ B) (hh : 0 < h)
    (s : Spread (fun y => v₁ (h*exp y)) c Bc Y)
    (hs : profile u v R C₃ (h*2) ≤ profile u v R C₃ h) :
    R (h*2)-R h ≤ h*(slopeCost*Y+moment 1*(c-u₁ (moment 1*h)))+3*C₃*h^2 := by
  have hκ := moment_pos 1 (by norm_num)
  have hl : exp (log 2) = 2 := exp_log (by norm_num)
  have hσ : |log 2| ≤ 1 := by
    rw [abs_of_pos (log_pos (by norm_num))]
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith only [this]
  have h₁ := pv.avg_step hh.le (log 2)
  rw [pv.split_slope hh.le s,hl] at h₁
  have h₂ := (le_abs_self _).trans (centred_bound s hσ)
  have h₃ := pu.tangent (a := moment 1*(h*2)) (c := moment 1*h) (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hh.le
  unfold profile at hs
  have he : h*(2-1)*((∫ y, (v₁ (h*exp (y+log 2))-c)*exp (1*y) ∂soft)+c*moment 1) =
      h*(∫ y, (v₁ (h*exp (y+log 2))-c)*exp (1*y) ∂soft)+h*(c*moment 1) := by ring
  rw [he] at h₁
  nlinarith only [hs,h₁,h₃,h₄]

theorem log_range {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/2) :
    |log (1+γ)| ≤ 2*γ ∧ |log (1-γ)| ≤ 2*γ := by
  have h₁ : 0 < 1+γ := by linarith only [hγ]
  have h₂ : 0 < 1-γ := by linarith only [hγ']
  constructor
  · rw [abs_of_nonneg (log_nonneg (by linarith only [hγ]))]
    have := log_le_sub_one_of_pos h₁
    linarith only [this,hγ]
  · rw [abs_of_nonpos (log_nonpos h₂.le (by linarith only [hγ]))]
    have := one_sub_inv_le_log_of_pos h₂
    have h₃ : (1-γ)⁻¹ ≤ 1+2*γ := by
      rw [inv_le_iff_one_le_mul₀ h₂]
      nlinarith only [hγ,hγ']
    linarith only [this,h₃]

/-- Second difference of the contact functional. -/
theorem pair_step (pu : Price u u₁ u₂ A) (pv : Price v v₁ v₂ B) (hh : 0 < h)
    (s : Spread (fun y => v₁ (h*exp y)) c Bc Y) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    (hp : profile u v R C₃ (h*(1+γ)) ≤ profile u v R C₃ h)
    (hm : profile u v R C₃ (h*(1-γ)) ≤ profile u v R C₃ h) :
    moment 1*γ*h/2*(u₁ (moment 1*h+moment 1*γ*h/2)-u₁ (moment 1*h-moment 1*γ*h/2)) ≤
      4*Spread.shiftCost 1*Y*(γ^2*h)+(2*R h-R (h*(1+γ))-R (h*(1-γ)))+2*C₃*(γ^2*h^2) := by
  have hκ := moment_pos 1 (by norm_num)
  have g₁ : 0 < 1+γ := by linarith only [hγ]
  have g₂ : 0 < 1-γ := by linarith only [hγ']
  obtain ⟨l₁,l₂⟩ := log_range hγ hγ'
  have a₁ := pv.avg_step hh.le (log (1+γ))
  have a₂ := pv.avg_step hh.le (log (1-γ))
  rw [pv.split_slope hh.le s,exp_log g₁] at a₁
  rw [pv.split_slope hh.le s,exp_log g₂] at a₂
  have a₃ := (le_abs_self _).trans (s.shift_two (j := 1) (by norm_num)
    (l₁.trans (by linarith only [hγ'])) (l₂.trans (by linarith only [hγ'])))
  have hc := Spread.shift_pos 1 (by norm_num)
  have hY := s.pos
  have a₄ : Spread.shiftCost 1*(|log (1+γ)|+|log (1-γ)|)*Y ≤ Spread.shiftCost 1*(4*γ)*Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [l₁,l₂]) hc.le) hY.le
  have hγh : 0 < h*γ := mul_pos hh hγ
  have a₅ := mul_le_mul_of_nonneg_left (a₃.trans a₄) hγh.le
  let m := moment 1*h
  let q := moment 1*γ*h/2
  have hq : 0 < q := by unfold q;positivity
  have hqm : q ≤ m/4 := by
    unfold q m
    have := mul_le_mul_of_nonneg_left hγ' (mul_pos hκ hh).le
    linarith only [this]
  have hm₀ : 0 < m := mul_pos hκ hh
  have b₁ := pu.tangent (a := m+2*q) (c := m+q) (by linarith only [hm₀,hq]) (by linarith only [hm₀,hq])
  have b₂ := pu.tangent (a := m+q) (c := m) (by linarith only [hm₀,hq]) hm₀.le
  have b₃ := pu.tangent (a := m) (c := m-q) hm₀.le (by linarith only [hm₀,hqm])
  have b₄ := pu.tangent (a := m-2*q) (c := m-q) (by linarith only [hm₀,hqm]) (by linarith only [hm₀,hqm])
  have b₅ := pu.tangent (a := m-q) (c := m) (by linarith only [hm₀,hqm]) hm₀.le
  have e₁ : moment 1*(h*(1+γ)) = m+2*q := by unfold m q;ring
  have e₂ : moment 1*(h*(1-γ)) = m-2*q := by unfold m q;ring
  unfold profile at hp hm
  rw [e₁] at hp
  rw [e₂] at hm
  change q*(u₁ (m+q)-u₁ (m-q)) ≤ _
  change u (m+2*q)-avg v (h*(1+γ))+R (h*(1+γ))-C₃*(h*(1+γ))^2 ≤
    u m-avg v h+R h-C₃*h^2 at hp
  change u (m-2*q)-avg v (h*(1-γ))+R (h*(1-γ))-C₃*(h*(1-γ))^2 ≤
    u m-avg v h+R h-C₃*h^2 at hm
  have b₆ : u m-u (m-2*q) ≤ q*u₁ (m-q)+(u m-u (m-q)) := by linarith only [b₄]
  have b₇ : u m-u (m-q) ≤ u₁ m*q := by linarith only [b₅]
  nlinarith only [hp,hm,a₁,a₂,a₅,b₁,b₂,b₆,b₇]
end

end Rate
end Visibility
