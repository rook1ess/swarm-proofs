module
public import Visibility.RateReward

@[expose] public section
noncomputable section
namespace Visibility

/-!
Comparison of scales at a contact. All terms of the curvature estimate are
small compared with the square of the error once the coefficient of the
penalty is large.
-/
namespace Rate
open Filter Topology Real

/-- The right side of the curvature estimate. -/
def burden (q h y γ : ℝ) :=
  q^4*√(1+y/h)+γ*y^2+q^8/(γ*h)+q^8*y/(γ*h^2)

/-- If the slope of the reward is at most P, every term of the curvature
estimate except one has a small factor. Here s is one over the root of the
coefficient of the reward. -/
theorem burden_bound {q h y γ P E s : ℝ} (hq : 0 < q) (hh : 0 < h) (hy : 0 ≤ y) (hγ : 0 < γ)
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hs : 0 ≤ s) (hyP : y ≤ P)
    (hl : (q^4/(q^4+h))^2+q^3/√(h+q^4) ≤ P*s) (hps : P*s ≤ 1/4) (hqE : q^2 ≤ E*s) :
    burden q h y γ ≤ (E*s)^2+√(2*E*P^3*s^3)+γ*P^2+(2*E*P^2*s^3)/γ+(4*P^2*s)/γ := by
  have hp : 0 < q^4 := by positivity
  have h₁ : (q^4/(q^4+h))^2 ≤ P*s :=
    (le_add_of_nonneg_right (by positivity)).trans hl
  have h₂ : q^3/√(h+q^4) ≤ P*s := (le_add_of_nonneg_left (by positivity)).trans hl
  have h₃ : q^4 ≤ h := by
    have : (q^4/(q^4+h))^2 ≤ (1/2)^2 := h₁.trans (by linarith only [hps])
    have := le_of_sq_le_sq this (by norm_num)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have h₄ : q^8 ≤ 4*P*s*h^2 := by
    have : q^4/(2*h) ≤ q^4/(q^4+h) :=
      div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [h₃])
    have := (pow_le_pow_left₀ (by positivity) this 2).trans h₁
    rw [div_pow,div_le_iff₀ (by positivity)] at this
    nlinarith only [this]
  have h₅ : q^6 ≤ 2*(P*s)^2*h := by
    have hr : 0 < √(h+q^4) := sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hr] at h₂
    have := pow_le_pow_left₀ (by positivity) h₂ 2
    rw [mul_pow,sq_sqrt (by positivity)] at this
    have h₆ : (P*s)^2*(h+q^4) ≤ (P*s)^2*(2*h) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₃]) (sq_nonneg _)
    nlinarith only [this,h₆]
  have h₆ : q^8 ≤ 2*E*P^2*s^3*h := by
    calc
      _ = q^2*q^6 := by ring
      _ ≤ (E*s)*(2*(P*s)^2*h) := mul_le_mul hqE h₅ (by positivity) (by positivity)
      _ = _ := by ring
  have h₇ : q^4 ≤ (E*s)^2 := by
    calc
      _ = (q^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hqE 2
  have t₁ : q^4*√(1+y/h) ≤ (E*s)^2+√(2*E*P^3*s^3) := by
    have hyh : 0 ≤ y/h := by positivity
    have f₁ : √(1+y/h) ≤ 1+√(y/h) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      have := sq_sqrt hyh
      nlinarith only [this,sqrt_nonneg (y/h)]
    have f₂ : q^4*√(y/h) ≤ √(2*E*P^3*s^3) := by
      apply le_sqrt_of_sq_le
      rw [mul_pow,sq_sqrt hyh,mul_div_assoc',div_le_iff₀ hh]
      calc
        _ = q^8*y := by ring
        _ ≤ (2*E*P^2*s^3*h)*P := mul_le_mul h₆ hyP hy (by positivity)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left f₁ hp.le
    linarith only [this,f₂,h₇]
  have t₂ : γ*y^2 ≤ γ*P^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyP 2) hγ.le
  have t₃ : q^8/(γ*h) ≤ (2*E*P^2*s^3)/γ := by
    rw [div_le_div_iff₀ (by positivity) hγ]
    have := mul_le_mul_of_nonneg_right h₆ hγ.le
    linarith only [this]
  have t₄ : q^8*y/(γ*h^2) ≤ (4*P^2*s)/γ := by
    rw [div_le_div_iff₀ (by positivity) hγ]
    have f₁ : q^8*y ≤ 4*P*s*h^2*P := mul_le_mul h₄ hyP hy (by positivity)
    have := mul_le_mul_of_nonneg_right f₁ hγ.le
    linarith only [this]
  unfold burden
  linarith only [t₁,t₂,t₃,t₄]

section
variable {ι : Type*} {l : Filter ι} {A q h y X : ι → ℝ}

theorem inverse_root (hA : Tendsto A l atTop) : Tendsto (fun i => 1/√(A i)) l (𝓝 0) :=
  (tendsto_sqrt_atTop.comp hA).const_div_atTop 1

theorem lift_small {A q h P : ℝ} (hA : 0 < A) (hl : lift A q h ≤ P) :
    (q^4/(q^4+h))^2+q^3/√(h+q^4) ≤ P*(1/√A) := by
  have hr : 0 < √A := sqrt_pos.mpr hA
  rw [mul_one_div,le_div_iff₀ hr,mul_comm]
  exact hl

theorem size_small {A q c X : ℝ} (hA : 0 < A) (hc : 0 < c) (hX : 0 ≤ X)
    (hE : c*(A*q^4) ≤ X^2) : q^2 ≤ (1/√c*X)*(1/√A) := by
  have hr : 0 < √A := sqrt_pos.mpr hA
  have hr' : 0 < √c := sqrt_pos.mpr hc
  have h₁ : (√c*√A*q^2)^2 ≤ X^2 := by
    calc
      _ = √c^2*√A^2*q^4 := by ring
      _ = c*(A*q^4) := by rw [sq_sqrt hA.le,sq_sqrt hc.le];ring
      _ ≤ _ := hE
  have h₂ := le_of_sq_le_sq h₁ hX
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,one_mul,div_div,le_div_iff₀ (by positivity)]
  linarith only [h₂]

/-- The error tends to zero along contacts with a growing penalty. -/
theorem error_zero (hA : Tendsto A l atTop) (hq : ∀ i, 0 < q i) (hh : ∀ i, 0 < h i)
    (hy : ∀ i, 0 ≤ y i) (hX : ∀ i, 0 ≤ X i) {B c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hB : 0 ≤ B) (hX' : ∀ i, X i ≤ B) (hy' : ∀ i, y i ≤ B) (hl : ∀ i, lift (A i) (q i) (h i) ≤ B)
    (hs : ∀ i, c*(A i*q i^4) ≤ X i^2)
    (hb : ∀ i, ∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → X i^2 ≤ C*burden (q i) (h i) (y i) γ) :
    Tendsto X l (𝓝 0) := by
  have hsq : Tendsto (fun i => X i^2) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let E := 1/√c*B
    have hE : 0 ≤ E := by unfold E;positivity
    let γ := min (1/2) (ε/(4*C*(B^2+1)))
    have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
    have hr := inverse_root hA
    have hlim : Tendsto (fun i => C*((E*(1/√(A i)))^2+√(2*E*B^3*(1/√(A i))^3)+γ*B^2+
        (2*E*B^2*(1/√(A i))^3)/γ+(4*B^2*(1/√(A i)))/γ)) l (𝓝 (C*(γ*B^2))) := by
      have g₁ := (hr.const_mul E).pow 2
      have g₂ := ((hr.pow 3).const_mul (2*E*B^3)).sqrt
      have g₃ := ((hr.pow 3).const_mul (2*E*B^2)).div_const γ
      have g₄ := (hr.const_mul (4*B^2)).div_const γ
      have g := ((((g₁.add g₂).add_const (γ*B^2)).add g₃).add g₄).const_mul C
      simpa using g
    have hv : C*(γ*B^2) < ε := by
      have g₁ : γ ≤ ε/(4*C*(B^2+1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at g₁
      nlinarith only [g₁,hε,mul_pos hC hγ]
    filter_upwards [hlim.eventually_lt_const hv,hA.eventually_gt_atTop 0,
      (hr.const_mul B).eventually_le_const (show B*0 < 1/4 by norm_num)] with i h₁ h₂ h₃
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    apply lt_of_le_of_lt _ h₁
    apply (hb i γ hγ (min_le_left _ _)).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply burden_bound (hq i) (hh i) (hy i) hγ hB hE (by positivity) (hy' i)
      (lift_small h₂ (hl i)) h₃
    apply (size_small h₂ hc (hX i) (hs i)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hX' i) (by positivity)
  have hh' := hsq.sqrt
  rw [sqrt_zero] at hh'
  exact hh'.congr fun i => sqrt_sq (hX i)

/-- The final contradiction between the scales. -/
theorem scale_false [l.NeBot] (hA : Tendsto A l atTop) (hq : ∀ i, 0 < q i) (hh : ∀ i, 0 < h i)
    (hy : ∀ i, 0 ≤ y i) (hX : ∀ i, 0 < X i) (hz : Tendsto X l (𝓝 0)) {B c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hB : 0 < B) (hy' : ∀ᶠ i in l, y i ≤ B*X i)
    (hl : ∀ᶠ i in l, lift (A i) (q i) (h i) ≤ B*X i) (hs : ∀ i, c*(A i*q i^4) ≤ X i^2)
    (hb : ∀ i, ∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → X i^2 ≤ C*burden (q i) (h i) (y i) γ) : False := by
  let E := 1/√c
  have hE : 0 < E := by unfold E;positivity
  let γ := min (1/2) (1/(4*C*B^2))
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hr := inverse_root hA
  let r := fun i => C*((E*(1/√(A i)))^2+√(2*E*B^3*(1/√(A i))^3)+γ*B^2+
    (2*E*B^2*(1/√(A i))^3)/γ+(4*B^2*(1/√(A i)))/γ)
  have hlim : Tendsto r l (𝓝 (C*(γ*B^2))) := by
    have g₁ := (hr.const_mul E).pow 2
    have g₂ := ((hr.pow 3).const_mul (2*E*B^3)).sqrt
    have g₃ := ((hr.pow 3).const_mul (2*E*B^2)).div_const γ
    have g₄ := (hr.const_mul (4*B^2)).div_const γ
    have g := ((((g₁.add g₂).add_const (γ*B^2)).add g₃).add g₄).const_mul C
    unfold r
    simpa using g
  have hv : C*(γ*B^2) < 1/2 := by
    have g₁ : γ ≤ 1/(4*C*B^2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at g₁
    linarith only [g₁]
  have hev : ∀ᶠ i in l, False := by
    have hz' := hz.eventually_le_const (show (0:ℝ) < 1 by norm_num)
    have hp := (hr.const_mul B).eventually_le_const (show B*0 < 1/4 by norm_num)
    filter_upwards [hlim.eventually_lt_const hv,hA.eventually_gt_atTop 0,hp,hz',hy',hl]
      with i h₁ h₂ h₃ h₄ h₅ h₆
    have hXi := hX i
    have hs₀ : 0 ≤ 1/√(A i) := by positivity
    have hps : B*X i*(1/√(A i)) ≤ 1/4 := by
      apply le_trans _ h₃
      apply mul_le_mul_of_nonneg_right _ hs₀
      exact mul_le_of_le_one_right hB.le h₄
    have g := burden_bound (hq i) (hh i) (hy i) hγ (P := B*X i) (E := E*X i) (by positivity)
      (by positivity) hs₀ h₅ (lift_small h₂ h₆) hps (size_small h₂ hc hXi.le (hs i))
    have e₁ : √(2*(E*X i)*(B*X i)^3*(1/√(A i))^3) = X i^2*√(2*E*B^3*(1/√(A i))^3) := by
      rw [show 2*(E*X i)*(B*X i)^3*(1/√(A i))^3 =
        (X i^2)^2*(2*E*B^3*(1/√(A i))^3) by ring,sqrt_mul (by positivity),
        sqrt_sq (by positivity)]
    have e₂ : (2*(E*X i)*(B*X i)^2*(1/√(A i))^3)/γ ≤ X i^2*((2*E*B^2*(1/√(A i))^3)/γ) := by
      have : (2*(E*X i)*(B*X i)^2*(1/√(A i))^3)/γ =
          X i*(X i^2*((2*E*B^2*(1/√(A i))^3)/γ)) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) h₄
    rw [e₁] at g
    have k := (hb i γ hγ (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left g hC.le)
    have k₁ : X i^2 ≤ X i^2*r i := by
      have f := mul_le_mul_of_nonneg_left e₂ hC.le
      let ρ := √(2*E*B^3*(1/√(A i))^3)
      calc
        _ ≤ _ := k
        _ = X i^2*(C*((E*(1/√(A i)))^2+ρ+γ*B^2+(4*B^2*(1/√(A i)))/γ))+
            C*((2*(E*X i)*(B*X i)^2*(1/√(A i))^3)/γ) := by
          change C*((E*X i*(1/√(A i)))^2+X i^2*ρ+γ*(B*X i)^2+
            (2*(E*X i)*(B*X i)^2*(1/√(A i))^3)/γ+(4*(B*X i)^2*(1/√(A i)))/γ) = _
          ring
        _ ≤ X i^2*(C*((E*(1/√(A i)))^2+ρ+γ*B^2+(4*B^2*(1/√(A i)))/γ))+
            C*(X i^2*((2*E*B^2*(1/√(A i))^3)/γ)) := add_le_add le_rfl f
        _ = X i^2*(C*((E*(1/√(A i)))^2+ρ+γ*B^2+(2*E*B^2*(1/√(A i))^3)/γ+
            (4*B^2*(1/√(A i)))/γ)) := by ring
    have k₂ : X i^2*r i < X i^2*(1/2) := mul_lt_mul_of_pos_left h₁ (by positivity)
    have k₃ : 0 < X i^2 := by positivity
    linarith only [k₁,k₂,k₃]
  exact (hev.exists).choose_spec
end

end Rate
end Visibility
