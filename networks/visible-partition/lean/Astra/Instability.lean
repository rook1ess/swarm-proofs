module

public import Astra.SkewFixed

@[expose] public section
noncomputable section
namespace Astra

theorem bound_second_terms {x u v q K z : ℝ}
    (hx : 0 ≤ x) (hu : x/2 ≤ u) (hu' : u ≤ x) (hq : 5 ≤ q)
    (hv : |v| ≤ q*x) (hz : 0 ≤ z)
    (he : |v| ≤ (1/(32*(2+q/2)))*x + K*z) (hK : (2+q/2)*K*x ≤ 1/8) :
    u + (q-4)/2*u^2 - 2*u*v - v^2/2 ≥ u + 3*x^2/32 - z/8 := by
  have hh : 0 ≤ u := by linarith
  have hq' : 0 < 2+q/2 := by linarith
  have h₁ : 2*u*v + v^2/2 ≤ (2+q/2)*x * |v| := by
    have ha := mul_le_mul_of_nonneg_left (le_abs_self v) hh
    have hb := mul_le_mul_of_nonneg_right hu' (abs_nonneg v)
    have hc := mul_le_mul_of_nonneg_right hv (abs_nonneg v)
    linarith [sq_abs v]
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg hq'.le hx)
  have heq : (2+q/2)*x*(1/(32*(2+q/2))*x + K*z) =
      x^2/32 + ((2+q/2)*K*x)*z := by field_simp
  rw [heq] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hK hz
  have h₄ : x^2/4 ≤ u^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg u)]

theorem second_impossible {x y u z ε : ℝ}
    (hx : x ≤ 1/4) (hx₀ : 0 ≤ x) (he : 0 < ε) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hu : u = (1-ε)*x) (hze : z = 16*ε^2) (heq : x = (1-z)*y+z)
    (hy : u+x^2/16-z/8 ≤ y) : False := by
  have h₁ : u+x^2/16-z/8 ≤ 3/8 := by
    rw [hu]; nlinarith [hz.1]
  have h₂ := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hz.2)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hz.1
  have hh : u+x^2/16+z/2 ≤ x := by linarith
  rw [hu,hze] at hh
  nlinarith [sq_nonneg (x-8*ε),sq_pos_of_pos he]

namespace Sym
variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L]
  (S : Sym L) {t z ε : ℝ} {μ : Balanced L}

theorem noisy_signal (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hf : S.noisy ht hz μ = μ) :
    sqSignal μ.val = (1-z)*sqSignal (S.bpLaw ht μ.property) + z := by
  have he := congrArg (fun x : Balanced L => sqSignal x.val) hf
  have hh := seed_signal hz (S.bpLaw ht μ.property)
  rw [vertex_signal,mul_one] at hh
  exact he.symm.trans hh

theorem cub_le (hi : Invariant μ.val) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1) :
    |S.cub t μ.val| ≤ qreal L*sqSignal μ.val := by
  have he : t*S.r^3 ≤ 1 := by
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg ht (sq_nonneg _)) S.hr.2.le).trans hr
  rw [cub, abs_mul, abs_of_nonneg (mul_nonneg ht (pow_pos S.hr.1 3).le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (skew_bound hi)

theorem positive_quadratic (hq : 5 ≤ qreal L) (ht : 0 ≤ t)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hi : Invariant μ.val)
    (hr : t*S.r^2 ∈ Set.Icc (1/2 : ℝ) 1)
    (hx : envelope L * sqSignal μ.val ≤ 1)
    (hx' : 6*(envelope L)^3 * sqSignal μ.val ≤ 1/32)
    (he : |S.cub t μ.val| ≤ (1/(32*(2+qreal L/2)))*sqSignal μ.val + S.seedCost*z)
    (hK : (2+qreal L/2)*S.seedCost*sqSignal μ.val ≤ 1/8) :
    S.lin t μ.val + sqSignal μ.val^2/16-z/8 ≤ sqSignal (S.bpLaw ht μ.property) := by
  have hu : sqSignal μ.val/2 ≤ S.lin t μ.val := by
    unfold lin
    linarith [mul_le_mul_of_nonneg_right hr.1 (signal_nonneg μ.val)]
  have h₁ := bound_second_terms (signal_nonneg μ.val) hu (S.lin_range ht hr.2).2 hq
    (S.cub_le hi ht hr.2) hz.1 he hK
  have h₂ := S.expansion hi μ.property ht hr.2 hx
  have h₃ := mul_le_mul_of_nonneg_right hx' (sq_nonneg (sqSignal μ.val))
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ qreal L - 1 by linarith)
    (sq_nonneg (sqSignal μ.val))
  apply le_of_mul_le_mul_left _ (qlarge L)
  linarith [mul_le_mul_of_nonneg_left h₁ (qlarge L).le]

/-- A fixed positive lower bound, uniform as the reveal probability goes to zero. -/
theorem instability (hq : 5 ≤ qreal L) :
    ∃ d : ℝ, 0 < d ∧ ∀ (ε t z : ℝ), ∀ ht : 0 ≤ t, ∀ hz : z ∈ Set.Icc (0 : ℝ) 1,
      0 < ε → ε ≤ 1/2 → t*S.r^2 = 1-ε → z = 16*ε^2 →
      ∀ μ : Balanced L, S.noisy ht hz μ = μ → Invariant μ.val → d < sqSignal μ.val := by
  have hp : 0 < 1/(32*(2+qreal L/2)) := by have := qpos L; positivity
  obtain ⟨d,hd,hsk⟩ := S.skew_small hp
  obtain ⟨d₁,h₁,h₁'⟩ := chooseSmall (envelope L) zero_lt_one
  obtain ⟨d₂,h₂,h₂'⟩ := chooseSmall (6*(envelope L)^3) (by norm_num : (0:ℝ)<1/32)
  obtain ⟨d₃,h₃,h₃'⟩ := chooseSmall ((2+qreal L/2)*S.seedCost) (by norm_num : (0:ℝ)<1/8)
  refine ⟨min (1/4) (min (min d d₁) (min d₂ d₃)),by positivity,?_⟩
  intro ε t z ht hz he hu hr hze μ hf hi
  by_contra! hx
  simp only [le_min_iff] at hx
  have hn := signal_nonneg μ.val
  have ht' : t*S.r^2 ∈ Set.Icc (1/2 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hc := S.positive_quadratic hq ht hz hi ht' (h₁' _ hn hx.2.1.2)
    (h₂' _ hn hx.2.2.1) (hsk t z ht hz μ hf hi ht'.2 hx.2.1.1) (h₃' _ hn hx.2.2.2)
  exact second_impossible hx.1 hn he hz (by unfold lin; rw [hr]) hze (S.noisy_signal ht hz hf) hc

end Sym
end Astra
