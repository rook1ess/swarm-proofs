module
public import Visibility.RatePrice

@[expose] public section
noncomputable section
namespace Visibility

/-!
The reward for a positive field and the final comparison of scales. The size of
the graph enters through q with q^8 equal to one over the number of vertices.
-/
namespace Rate
open Filter Topology Real

def reward (A q h : ℝ) := √A*(q^4*h/(q^4+h)+2*q^3*(√(h+q^4)-q^2))

/-- The size of the slope of the reward. -/
def lift (A q h : ℝ) := √A*((q^4/(q^4+h))^2+q^3/√(h+q^4))

section
variable {A q h : ℝ}

theorem reward_zero (hq : 0 < q) : reward A q 0 = 0 := by
  unfold reward
  have he : √(0+q^4) = q^2 := by
    rw [zero_add,show q^4 = (q^2)^2 by ring]
    exact sqrt_sq (by positivity)
  rw [he]
  simp

theorem reward_cont (hq : 0 < q) : ContinuousOn (reward A q) (Set.Ici 0) := by
  intro h hh
  have hp : q^4+h ≠ 0 := by
    have : 0 ≤ h := hh
    positivity
  unfold reward
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)

theorem root_gap (_hq : 0 < q) (hh : 0 ≤ h) : q^2 ≤ √(h+q^4) := by
  apply le_sqrt_of_sq_le
  nlinarith only [hh]

theorem reward_nonneg (hq : 0 < q) (hh : 0 ≤ h) : 0 ≤ reward A q h := by
  have h₁ := sub_nonneg.mpr (root_gap hq hh)
  unfold reward
  positivity

theorem lift_nonneg (hq : 0 < q) (hh : 0 ≤ h) : 0 ≤ lift A q h := by
  unfold lift
  positivity

theorem root_upper (hq : 0 < q) (hh : 0 ≤ h) : √(h+q^4)-q^2 ≤ √h := by
  have h₁ : √(h+q^4) ≤ √h+q^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hs : √h^2 = h := sq_sqrt hh
    nlinarith only [hs,show 0 ≤ √h*q^2 by positivity]
  linarith only [h₁]

/-- The reward is absorbed by the penalties. -/
theorem reward_le {C : ℝ} (hC : 0 < C) (hA : 16 ≤ A) (hA' : 2048/C ≤ A) (hq : 0 < q)
    (hh : 0 ≤ h) : reward A q h ≤ A*q^4/2+C/2*h^2 := by
  have hA₀ : 0 < A := by linarith only [hA]
  let a := √A
  have ha : a^2 = A := sq_sqrt hA₀.le
  have ha₀ : 4 ≤ a := by
    apply le_sqrt_of_sq_le
    linarith only [hA]
  have h₁ : q^4*h/(q^4+h) ≤ q^4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ q^4*q^4 by positivity]
  have h₂ := root_upper hq hh
  let x := √h
  have hx : 0 ≤ x := sqrt_nonneg _
  have hx' : x^2 = h := sq_sqrt hh
  have h₃ : a*(2*q^3*x) ≤ A*q^4/4+C/2*h^2 := by
    rw [← hx',← ha]
    by_cases hc : 8*x ≤ a*q
    · have : a*(2*q^3)*(8*x) ≤ a*(2*q^3)*(a*q) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      have hz : 0 ≤ C/2*(x^2)^2 := by positivity
      nlinarith only [this,hz]
    · have hc' : a*q ≤ 8*x := (not_le.mp hc).le
      have h₄ : (a*q)^3 ≤ (8*x)^3 := pow_le_pow_left₀ (by positivity) hc' 3
      have h₅ : 2048 ≤ A*C := (div_le_iff₀ hC).mp hA'
      have h₆ : a*(2*q^3*x)*A ≤ C/2*(x^2)^2*A := by
        calc
          _ = 2*x*(a*q)^3 := by rw [← ha];ring
          _ ≤ 2*x*(8*x)^3 := mul_le_mul_of_nonneg_left h₄ (by positivity)
          _ = 1024*x^4 := by ring
          _ ≤ A*C/2*x^4 := mul_le_mul_of_nonneg_right (by linarith only [h₅]) (by positivity)
          _ = _ := by ring
      have h₇ := le_of_mul_le_mul_right h₆ hA₀
      have hz : 0 ≤ a^2*q^4/4 := by positivity
      linarith only [h₇,hz]
  have h₄ : a*q^4 ≤ A*q^4/4 := by
    have : a*4 ≤ a*a := mul_le_mul_of_nonneg_left ha₀ (by linarith only [ha₀])
    have h₅ : a*4 ≤ A := by rw [← ha];linarith only [this]
    have h₆ := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ q^4 by positivity)
    linarith only [h₆]
  have h₅ : a*(q^4*h/(q^4+h)) ≤ a*q^4 := mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg _)
  have h₆ : a*(2*q^3*(√(h+q^4)-q^2)) ≤ a*(2*q^3*x) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (sqrt_nonneg _)
  change a*(q^4*h/(q^4+h)+2*q^3*(√(h+q^4)-q^2)) ≤ _
  rw [mul_add]
  linarith only [h₃,h₄,h₅,h₆]

theorem reward_start (hq : 0 < q) (hh : 0 ≤ h) (hh' : h ≤ q^4) :
    √A*(h/2) ≤ reward A q h := by
  have h₁ := sub_nonneg.mpr (root_gap hq hh)
  unfold reward
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have h₂ : h/2 ≤ q^4*h/(q^4+h) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh' hh]
  have h₃ : 0 ≤ 2*q^3*(√(h+q^4)-q^2) := by positivity
  linarith only [h₂,h₃]

/-- Doubling the strength gains the size of the slope. -/
theorem reward_double (hq : 0 < q) (hh : 0 < h) :
    h/2*lift A q h ≤ reward A q (h*2)-reward A q h := by
  let a := h+q^4
  have ha : 0 < a := by unfold a;positivity
  let x := √a
  let y := √(h*2+q^4)
  have hx : 0 < x := sqrt_pos.mpr ha
  have hx' : x^2 = a := sq_sqrt ha.le
  have hy : 0 ≤ y := sqrt_nonneg _
  have hy' : y^2 = h*2+q^4 := sq_sqrt (by positivity)
  have h₁ : h/2*(q^4/(q^4+h))^2 ≤ q^4*(h*2)/(q^4+h*2)-q^4*h/(q^4+h) := by
    have he : q^4*(h*2)/(q^4+h*2)-q^4*h/(q^4+h) = (q^4)^2*h/((q^4+h*2)*(q^4+h)) := by
      field_simp
      ring
    rw [he,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : (q^4+h*2)*(q^4+h) ≤ 2*(q^4+h)^2 := by
      nlinarith only [show 0 ≤ q^4*(q^4+h) by positivity]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ h/2*(q^4)^2 by positivity)
    linarith only [h₃]
  have h₂ : h/2*(q^3/x) ≤ 2*q^3*(y-x) := by
    have h₃ : y ≤ 2*x := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,hx',hy']
      unfold a
      nlinarith only [hh,show 0 ≤ q^4 by positivity]
    have h₄ : (y-x)*(y+x) = h := by
      have : y^2-x^2 = h := by rw [hx',hy'];unfold a;ring
      linarith only [this]
    have h₅ : x ≤ y := by
      by_contra! hn
      have : (y-x)*(y+x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hn])
        (by positivity)
      linarith only [this,h₄,hh]
    have h₆ : h ≤ (y-x)*(3*x) := by
      rw [← h₄]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₃]) (sub_nonneg.mpr h₅)
    rw [← mul_div_assoc,div_le_iff₀ hx]
    have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ q^3 by positivity)
    have h₈ : 0 ≤ q^3*((y-x)*x) := by
      have := sub_nonneg.mpr h₅
      positivity
    linarith only [h₇,h₈]
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sqrt_nonneg A)
  unfold reward lift
  change h/2*(√A*((q^4/(q^4+h))^2+q^3/x)) ≤ √A*(q^4*(h*2)/(q^4+h*2)+2*q^3*(y-q^2))-
    √A*(q^4*h/(q^4+h)+2*q^3*(x-q^2))
  linarith only [h₃]

/-- The concavity of the reward on the scale of the strength. -/
theorem reward_bend (hq : 0 < q) (hh : 0 < h) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/2) :
    2*reward A q h-reward A q (h*(1+γ))-reward A q (h*(1-γ)) ≤ 3*lift A q h*(γ^2*h) := by
  let a := h+q^4
  let δ := γ*h
  have hp : 0 < q^4 := by positivity
  have ha : 0 < a := by unfold a;positivity
  have hδ : 0 < δ := mul_pos hγ hh
  have hδ' : 2*δ ≤ a := by
    have : γ*h ≤ 1/2*h := mul_le_mul_of_nonneg_right hγ' hh.le
    unfold δ a
    linarith only [this,hp]
  have hh' : h ≤ a := by unfold a;linarith only [hp]
  have g₁ : 0 < a+δ := by positivity
  have g₂ : 0 < a-δ := by linarith only [hδ',hδ]
  have e₁ : q^4+h*(1+γ) = a+δ := by unfold a δ;ring
  have e₂ : q^4+h*(1-γ) = a-δ := by unfold a δ;ring
  have e₃ : q^4+h = a := by unfold a;ring
  have h₁ : 2*(q^4*h/a)-q^4*(h*(1+γ))/(a+δ)-q^4*(h*(1-γ))/(a-δ) ≤ 3*(q^4/a)^2*(γ^2*h) := by
    have he : 2*(q^4*h/a)-q^4*(h*(1+γ))/(a+δ)-q^4*(h*(1-γ))/(a-δ) =
        (q^4)^2*(2*δ^2)/(a*(a+δ)*(a-δ)) := by
      have f₁ : h*(1+γ) = a+δ-q^4 := by rw [← e₁];ring
      have f₂ : h*(1-γ) = a-δ-q^4 := by rw [← e₂];ring
      have f₃ : h = a-q^4 := by unfold a;ring
      rw [f₁,f₂]
      have f₄ : q^4*h = q^4*(a-q^4) := by rw [← f₃]
      rw [f₄]
      field_simp
      ring
    rw [he,div_pow]
    have f₅ : 3*((q^4)^2/a^2)*(γ^2*h) = (q^4)^2*(3*(γ^2*h))/a^2 := by ring
    rw [f₅,div_le_div_iff₀ (by positivity) (by positivity)]
    have f₆ : 4*((a+δ)*(a-δ)) ≥ 3*a^2 := by nlinarith only [hδ',hδ,ha]
    have f₇ : δ^2*a ≤ γ^2*h*a^2 := by
      unfold δ
      have := mul_le_mul_of_nonneg_left hh' (show 0 ≤ γ^2*h*a by positivity)
      nlinarith only [this]
    have f₈ : 2*δ^2*a^2 ≤ 3*(γ^2*h)*(a*(a+δ)*(a-δ)) := by
      have f₉ := mul_le_mul_of_nonneg_left f₆ (show 0 ≤ γ^2*h*a by positivity)
      have f₀ := mul_le_mul_of_nonneg_right f₇ ha.le
      nlinarith only [f₉,f₀]
    have := mul_le_mul_of_nonneg_left f₈ (show 0 ≤ (q^4)^2 by positivity)
    linarith only [this]
  let x := √a
  have hx : 0 < x := sqrt_pos.mpr ha
  have hx' : x^2 = a := sq_sqrt ha.le
  have h₂ : 2*x-√(a+δ)-√(a-δ) ≤ γ^2*h/x := by
    let y := √(a+δ)
    let z := √(a-δ)
    have hy : 0 ≤ y := sqrt_nonneg _
    have hz : 0 ≤ z := sqrt_nonneg _
    have hy' : y^2 = a+δ := sq_sqrt g₁.le
    have hz' : z^2 = a-δ := sq_sqrt g₂.le
    have f₁ : a-δ^2/a ≤ y*z := by
      have hn : 0 ≤ a-δ^2/a := by
        rw [sub_nonneg,div_le_iff₀ ha]
        nlinarith only [hδ',hδ,ha]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow y z,hy',hz']
      have : (a-δ^2/a)^2 = a^2-2*δ^2+(δ^2/a)^2 := by
        field_simp
        ring
      rw [this]
      have f₂ : (δ^2/a)^2 ≤ δ^2 := by
        rw [div_pow,div_le_iff₀ (by positivity)]
        have : δ^2 ≤ a^2 := by nlinarith only [hδ',hδ,ha]
        nlinarith only [mul_le_mul_of_nonneg_left this (sq_nonneg δ)]
      linarith only [f₂]
    have f₂ : (2*x-(y+z))*(2*x) ≤ 2*(δ^2/a) := by
      have f₃ : (2*x-(y+z))*(2*x+(y+z)) ≤ 2*(δ^2/a) := by
        have : (2*x-(y+z))*(2*x+(y+z)) = 4*a-(a+δ+(a-δ)+2*(y*z)) := by
          linear_combination 4*hx'-hy'-hz'
        rw [this]
        linarith only [f₁]
      by_cases hc : 0 ≤ 2*x-(y+z)
      · have : 0 ≤ (2*x-(y+z))*(y+z) := mul_nonneg hc (by positivity)
        linarith only [f₃,this]
      · have h₄ : (2*x-(y+z))*(2*x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le (by positivity)
        have h₅ : 0 ≤ 2*(δ^2/a) := by positivity
        linarith only [h₄,h₅]
    have f₃ : δ^2/a ≤ γ^2*h := by
      rw [div_le_iff₀ ha]
      unfold δ
      have := mul_le_mul_of_nonneg_left hh' (show 0 ≤ γ^2*h by positivity)
      linarith only [this]
    rw [le_div_iff₀ hx]
    change (2*x-y-z)*x ≤ _
    linarith only [f₂,f₃]
  have h₃ : 2*(2*q^3*(x-q^2))-2*q^3*(√(a+δ)-q^2)-2*q^3*(√(a-δ)-q^2) ≤
      2*(q^3/x)*(γ^2*h) := by
    have := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*q^3 by positivity)
    calc
      _ = 2*q^3*(2*x-√(a+δ)-√(a-δ)) := by ring
      _ ≤ 2*q^3*(γ^2*h/x) := this
      _ = _ := by ring
  have h₄ : 0 ≤ q^3/x*(γ^2*h) := by positivity
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₁ (h₃.trans
    (show 2*(q^3/x)*(γ^2*h) ≤ 3*(q^3/x)*(γ^2*h) by linarith only [h₄]))) (sqrt_nonneg A)
  have e₄ : h*(1+γ)+q^4 = a+δ := by rw [← e₁];ring
  have e₅ : h*(1-γ)+q^4 = a-δ := by rw [← e₂];ring
  unfold reward lift
  rw [e₁,e₂,e₃,e₄,e₅]
  change 2*(√A*(q^4*h/a+2*q^3*(x-q^2)))-√A*(q^4*(h*(1+γ))/(a+δ)+2*q^3*(√(a+δ)-q^2))-
    √A*(q^4*(h*(1-γ))/(a-δ)+2*q^3*(√(a-δ)-q^2)) ≤ 3*(√A*((q^4/a)^2+q^3/x))*(γ^2*h)
  linarith only [h₅]
end

end Rate
end Visibility
