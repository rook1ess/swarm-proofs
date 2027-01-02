module
public import Visibility.RateEdges

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Choice of a density at which a growing function grows slowly compared with its size. -/
namespace Inside

/-- At a maximum from the right the derivative is not positive. -/
theorem deriv_right_max {f : ℝ → ℝ} {D x v : ℝ} (h : HasDerivAt f D x) (hx : x < v)
    (hm : ∀ y ∈ Set.Ioo x v, f y ≤ f x) : D ≤ 0 := by
  by_contra hD
  push Not at hD
  have h₁ := (hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hD)
  have hs : Set.Ioi x ⊆ {x}ᶜ := fun y hy => (Set.mem_Ioi.mp hy).ne'
  have h₂ : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y := h₁.filter_mono (nhdsWithin_mono _ hs)
  obtain ⟨y,hy,hy'⟩ := (h₂.and (Ioo_mem_nhdsGT hx)).exists
  have h₃ := hm y hy'
  rw [slope_def_field] at hy
  have h₄ : 0 < y-x := sub_pos.mpr hy'.1
  have h₅ := (div_pos_iff_of_pos_right h₄).mp hy
  linarith

/-- A density where the growth rate is at most `η*n` and the size is large. -/
theorem slow_point {g g' : ℝ → ℝ} {n v η B : ℝ} (hn : 0 < n) (hη : 0 < η) (hB : 0 < B)
    (hv : 1/n < v) (hv₁ : v < 1) (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hb : B ≤ g (1/n)) (hh : g v ≤ 4*n) (hl : 4 < B*(η*(v-1/n))) :
    ∃ x ∈ Set.Ico (1/n) v, g' x ≤ η*n*g x ∧ B ≤ g x ∧ B*(η*n*(x-1/n)) ≤ g x := by
  have h₀ : 0 < 1/n := by positivity
  let e := fun x => Real.exp (-(η*n*x))
  let f := fun x => g x*e x
  have he (x : ℝ) : HasDerivAt e (e x*(-(η*n))) x := by
    have h := ((hasDerivAt_id x).const_mul (η*n)).neg.exp
    simpa [e] using h
  have hf (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt f (g' x*e x+g x*(e x*(-(η*n)))) x := (hg x hx).mul (he x)
  have hc : ContinuousOn f (Set.Icc (1/n) v) := fun x hx =>
    (hf x ⟨h₀.trans_le hx.1,hx.2.trans_lt hv₁⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨1/n,le_rfl,hv.le⟩ hc
  have hx₀ : x ∈ Set.Ioo (0:ℝ) 1 := ⟨h₀.trans_le hx.1,hx.2.trans_lt hv₁⟩
  have h₁ : g (1/n)*Real.exp (η*n*(x-1/n)) ≤ g x := by
    have h := hm (show 1/n ∈ Set.Icc (1/n) v from ⟨le_rfl,hv.le⟩)
    change g (1/n)*Real.exp (-(η*n*(1/n))) ≤ g x*Real.exp (-(η*n*x)) at h
    have h₂ := mul_le_mul_of_nonneg_right h (Real.exp_pos (η*n*x)).le
    have h₃ : Real.exp (-(η*n*(1/n)))*Real.exp (η*n*x) = Real.exp (η*n*(x-1/n)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h₄ : Real.exp (-(η*n*x))*Real.exp (η*n*x) = 1 := by
      rw [← Real.exp_add]
      simp
    rwa [mul_assoc (g (1/n)),h₃,mul_assoc (g x),h₄,mul_one] at h₂
  have h₂ : 0 ≤ η*n*(x-1/n) := by
    have := sub_nonneg.mpr hx.1
    positivity
  have h₃ : B*(1+η*n*(x-1/n)) ≤ g x := by
    refine le_trans ?_ h₁
    have h₄ := Real.add_one_le_exp (η*n*(x-1/n))
    exact mul_le_mul hb (by linarith) (by linarith) (hB.le.trans hb)
  have h₄ : B ≤ g x := by nlinarith
  have h₅ : B*(η*n*(x-1/n)) ≤ g x := by nlinarith
  have hxv : x < v := by
    refine lt_of_le_of_ne hx.2 fun h => ?_
    subst h
    have h₆ := h₅.trans hh
    have h₇ : B*(η*n*(x-1/n)) = B*(η*(x-1/n))*n := by ring
    rw [h₇] at h₆
    have := le_of_mul_le_mul_right h₆ hn
    linarith
  refine ⟨x,⟨hx.1,hxv⟩,?_,h₄,h₅⟩
  have h₆ := deriv_right_max (hf x hx₀) hxv fun y hy => hm ⟨hx.1.trans hy.1.le,hy.2.le⟩
  have h₇ : 0 < e x := Real.exp_pos _
  have h₈ : (g' x-η*n*g x)*e x ≤ 0 := by
    convert h₆ using 1
    ring
  have := nonpos_of_mul_nonpos_left h₈ h₇
  linarith

/-- A density below `1/n` where the growth rate is at most `2*n` times the size at `1/n`. -/
theorem early_point {g g' : ℝ → ℝ} {n : ℝ} (hn : 1 < n)
    (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g (g' x) x) (h₀ : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 ≤ g x) :
    ∃ x ∈ Set.Ioo (1/(2*n)) (1/n), g' x ≤ 2*n*g (1/n) := by
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have h₁ : 1/(2*n) < 1/n := one_div_lt_one_div_of_lt hn₀ (by linarith)
  have h₂ : 0 < 1/(2*n) := by positivity
  have h₃ : 1/n < 1 := by rw [div_lt_one hn₀];exact hn
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope g g' h₁
    (fun x hx => (hg x ⟨h₂.trans_le hx.1,hx.2.trans_lt h₃⟩).continuousAt.continuousWithinAt)
    fun x hx => hg x ⟨h₂.trans hx.1,hx.2.trans h₃⟩
  refine ⟨x,hx,?_⟩
  have h₄ : 1/n-1/(2*n) = 1/(2*n) := by field_simp;norm_num
  rw [he,h₄,div_div_eq_mul_div,div_one]
  have h₅ := h₀ (1/(2*n)) ⟨h₂,h₁.trans h₃⟩
  nlinarith

end Inside
end Visibility
