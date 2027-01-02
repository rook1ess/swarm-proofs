module
public import Visibility.RateWindow

@[expose] public section
noncomputable section
namespace Visibility

/-!
The price without average at a contact in the strength of the field. The
contact bounds its second derivative and the increments of its slope.
-/
namespace Rate
open MeasureTheory Filter Topology Real

section
variable {u u₁ u₂ v v₁ v₂ : ℝ → ℝ} {A B Aq q : ℝ} {h C₃ c Bc Y H n γ : ℝ}

/-- All scales that can appear in the increments of the slopes. -/
def reach (Aq q C₃ h Y : ℝ) := Y+lift Aq q h+C₃*h

theorem reach_pos (hq : 0 < q) (hh : 0 ≤ h) (hC : 0 ≤ C₃) (hY : 0 < Y) :
    0 < reach Aq q C₃ h Y := by
  have h₁ := lift_nonneg (A := Aq) hq hh
  have h₂ := mul_nonneg hC hh
  unfold reach
  linarith only [hY,h₁,h₂]

/-- A maximum of the contact functional in the strength. -/
structure Touch (u u₁ u₂ v v₁ v₂ : ℝ → ℝ) (A B Aq q h C₃ c Bc Y H : ℝ) : Prop where
  left : Price u u₁ u₂ A
  right : Price v v₁ v₂ B
  size : 0 < q
  strength : 0 < h
  room : 2*h ≤ H
  penalty : 0 ≤ C₃
  spread : Spread (fun y => v₁ (h*exp y)) c Bc Y
  maximal : ∀ h', 0 ≤ h' → h' ≤ H →
    profile u v (reward Aq q) C₃ h' ≤ profile u v (reward Aq q) C₃ h

namespace Touch

theorem lift_bound (k : Touch u u₁ u₂ v v₁ v₂ A B Aq q h C₃ c Bc Y H) :
    lift Aq q h ≤ 2*slopeCost*Y+2*moment 1*(c-u₁ (moment 1*h))+6*C₃*h := by
  have hh := k.strength
  have hs := k.maximal (h*2) (by positivity) (by linarith only [k.room])
  have h₁ := double_step k.left k.right hh k.spread hs
  have h₂ := (reward_double (A := Aq) k.size hh).trans h₁
  have h₃ : h*(lift Aq q h) ≤
      h*(2*slopeCost*Y+2*moment 1*(c-u₁ (moment 1*h))+6*C₃*h) := by
    linarith only [h₂]
  exact le_of_mul_le_mul_left h₃ hh

def gapCost := 2/moment 1*(4*Spread.shiftCost 1+3)

theorem gapCost_pos : 0 < gapCost := by
  have h₁ := moment_pos 1 (by norm_num)
  have h₂ := Spread.shift_pos 1 (by norm_num)
  unfold gapCost
  positivity

theorem gap_bound (k : Touch u u₁ u₂ v v₁ v₂ A B Aq q h C₃ c Bc Y H) (hγ : 0 < γ)
    (hγ' : γ ≤ 1/2) :
    u₁ (moment 1*h+moment 1*γ*h/2)-u₁ (moment 1*h-moment 1*γ*h/2) ≤
      gapCost*γ*reach Aq q C₃ h Y := by
  have hh := k.strength
  have hκ := moment_pos 1 (by norm_num)
  have hs := Spread.shift_pos 1 (by norm_num)
  have hY := k.spread.pos
  have hq : 0 < h*γ := mul_pos hh hγ
  have hr : h*γ ≤ h/2 := by
    have := mul_le_mul_of_nonneg_left hγ' hh.le
    linarith only [this]
  have h₁ := pair_step k.left k.right hh k.spread hγ hγ'
    (k.maximal _ (by positivity) (by linarith only [hr,k.room,hh]))
    (k.maximal _ (by nlinarith only [hr,hh]) (by linarith only [hq,k.room,hh]))
  have h₂ := reward_bend (A := Aq) k.size hh hγ hγ'
  have hl := lift_nonneg (A := Aq) k.size hh.le
  have hC := k.penalty
  let D := u₁ (moment 1*h+moment 1*γ*h/2)-u₁ (moment 1*h-moment 1*γ*h/2)
  have h₃ : moment 1*γ*h/2*D ≤ γ^2*h*((4*Spread.shiftCost 1+3)*reach Aq q C₃ h Y) := by
    have e₁ : 0 ≤ γ^2*h*(3*Y+4*Spread.shiftCost 1*(lift Aq q h+C₃*h)+C₃*h) := by positivity
    unfold reach
    have e₂ := h₁.trans (add_le_add (add_le_add le_rfl h₂) le_rfl)
    change moment 1*γ*h/2*D ≤ _ at e₂
    linarith only [e₁,e₂]
  have h₄ : (moment 1*γ*h/2)*D ≤ (moment 1*γ*h/2)*(gapCost*γ*reach Aq q C₃ h Y) := by
    apply h₃.trans_eq
    unfold gapCost
    field_simp
  exact le_of_mul_le_mul_left h₄ (by positivity)

theorem curve_bound (k : Touch u u₁ u₂ v v₁ v₂ A B Aq q h C₃ c Bc Y H) :
    u₂ (moment 1*h) ≤ 2*gapCost/moment 1*(reach Aq q C₃ h Y/h) := by
  have hh := k.strength
  have hκ := moment_pos 1 (by norm_num)
  let m := moment 1*h
  have hm : 0 < m := mul_pos hκ hh
  have hd := k.left.second m hm.le
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono (0:ℝ) (fun x (hx : x ∈ Set.Ioi 0) => (Set.mem_Ioi.mp hx).ne'))
  apply le_of_tendsto hs
  have hr : 0 < moment 1*h/4 := by positivity
  filter_upwards [Ioc_mem_nhdsGT hr] with x hx
  have hx₀ := hx.1
  let γ := 2*x/(moment 1*h)
  have hγ : 0 < γ := by unfold γ;positivity
  have hγ' : γ ≤ 1/2 := by
    unfold γ
    rw [div_le_iff₀ (by positivity)]
    linarith only [hx.2]
  have he : moment 1*γ*h/2 = x := by
    unfold γ
    field_simp
  have h₁ := k.gap_bound hγ hγ'
  rw [he] at h₁
  have hx₁ : x ≤ m/4 := hx.2
  have h₂ : u₁ (m-x) ≤ u₁ m :=
    k.left.mono (by linarith only [hx₁,hm]) (by linarith only [hx₀])
  have h₃ : u₁ (m+x)-u₁ m ≤ gapCost*γ*reach Aq q C₃ h Y := by
    change u₁ (m+x)-u₁ (m-x) ≤ _ at h₁
    linarith only [h₁,h₂]
  rw [smul_eq_mul,← div_eq_inv_mul,div_le_iff₀ hx₀]
  apply h₃.trans_eq
  unfold γ
  field_simp

def pointCost := (1+2*gapCost/moment 1)+gapCost^2+2/moment 1+4*gapCost/moment 1^2

/-- The window of the first price at the contact. -/
theorem point_window (k : Touch u u₁ u₂ v v₁ v₂ A B Aq q h C₃ c Bc Y H) (hn : 0 < n)
    (hn' : 1/n ≤ q^8) (hγ : 0 < γ) (hγ' : γ ≤ 1/2) :
    window u₁ u₂ n (moment 1*h) (moment 1*γ*h/2) ≤
      pointCost*burden q h (reach Aq q C₃ h Y) γ := by
  have hh := k.strength
  have hq := k.size
  have hκ := moment_pos 1 (by norm_num)
  have hg := gapCost_pos
  have hy := reach_pos (Aq := Aq) k.size hh.le k.penalty k.spread.pos
  let y := reach Aq q C₃ h Y
  let m := moment 1*h
  let s := moment 1*γ*h/2
  have hm : 0 < m := mul_pos hκ hh
  have hs : 0 < s := by unfold s;positivity
  have hsm : s ≤ m := by
    have : moment 1*h*γ ≤ moment 1*h*(1/2) := mul_le_mul_of_nonneg_left hγ' hm.le
    unfold s m
    linarith only [this,hm,show m = moment 1*h from rfl]
  let D := u₁ (m+s)-u₁ (m-s)
  have hD : D ≤ gapCost*γ*y := k.gap_bound hγ hγ'
  have hD₀ : 0 ≤ D := sub_nonneg.mpr (k.left.mono (by linarith only [hsm]) (by linarith only [hs]))
  have hc₀ := k.left.curve m hm.le
  have hc : u₂ m ≤ 2*gapCost/moment 1*(y/h) := k.curve_bound
  let K := 2*gapCost/moment 1
  have hK : 0 ≤ K := by unfold K;positivity
  have t₁ : √((1+u₂ m)/n) ≤ (1+K)*(q^4*√(1+y/h)) := by
    have e₁ : √((1+u₂ m)/n) ≤ q^4*√(1+u₂ m) := by
      rw [div_eq_mul_one_div,sqrt_mul (by positivity),mul_comm]
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      rw [show q^4 = √((q^4)^2) from (sqrt_sq (by positivity)).symm]
      exact sqrt_le_sqrt (hn'.trans_eq (by ring))
    have e₂ : √(1+u₂ m) ≤ (1+K)*√(1+y/h) :=
      (sqrt_le_sqrt (add_le_add le_rfl hc)).trans (root_scale hK (by positivity))
    have := mul_le_mul_of_nonneg_left e₂ (show 0 ≤ q^4 by positivity)
    linarith only [e₁,this]
  have t₂ : D^2 ≤ gapCost^2*(γ*y^2) := by
    have e₁ := pow_le_pow_left₀ hD₀ hD 2
    apply e₁.trans
    have e₂ : γ^2 ≤ γ := by nlinarith only [hγ,hγ']
    have := mul_le_mul_of_nonneg_right e₂ (show 0 ≤ gapCost^2*y^2 by positivity)
    linarith only [this]
  have t₃ : (s+D)/(n*s^2) ≤ 2/moment 1*(q^8/(γ*h))+4*gapCost/moment 1^2*(q^8*y/(γ*h^2)) := by
    have e₁ : (s+D)/(n*s^2) = 1/n*((s+D)/s^2) := by field_simp
    rw [e₁]
    have e₂ : (s+D)/s^2 ≤ (s+gapCost*γ*y)/s^2 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hD) (by positivity)
    have e₃ : 0 ≤ (s+D)/s^2 := by positivity
    apply (mul_le_mul hn' e₂ e₃ (by positivity)).trans_eq
    unfold s
    field_simp
    ring
  have hb : burden q h y γ = q^4*√(1+y/h)+γ*y^2+q^8/(γ*h)+q^8*y/(γ*h^2) := rfl
  have b₁ : 0 ≤ q^4*√(1+y/h) := by positivity
  have b₂ : 0 ≤ γ*y^2 := by positivity
  have b₃ : 0 ≤ q^8/(γ*h) := by positivity
  have b₄ : 0 ≤ q^8*y/(γ*h^2) := by positivity
  have a₁ : 0 ≤ gapCost^2 := sq_nonneg _
  have a₂ : 0 ≤ 2/moment 1 := by positivity
  have a₃ : 0 ≤ 4*gapCost/moment 1^2 := by positivity
  have t₀ : ∀ {a b : ℝ}, a ≤ pointCost → 0 ≤ b → a*b ≤ pointCost*b :=
    fun ha hb => mul_le_mul_of_nonneg_right ha hb
  have s₁ := t₀ (a := 1+K) (by unfold pointCost K;linarith only [a₁,a₂,a₃]) b₁
  have s₂ := t₀ (a := gapCost^2) (by
    unfold pointCost
    linarith only [hK,show K = 2*gapCost/moment 1 from rfl,a₂,a₃]) b₂
  have s₃ := t₀ (a := 2/moment 1) (by
    unfold pointCost
    linarith only [hK,show K = 2*gapCost/moment 1 from rfl,a₁,a₃]) b₃
  have s₄ := t₀ (a := 4*gapCost/moment 1^2) (by
    unfold pointCost
    linarith only [hK,show K = 2*gapCost/moment 1 from rfl,a₁,a₂]) b₄
  change √((1+u₂ m)/n)+(D^2+(s+D)/(n*s^2)) ≤ pointCost*burden q h y γ
  rw [hb]
  linarith only [t₁,t₂,t₃,s₁,s₂,s₃,s₄]

end Touch
end

end Rate
end Visibility
