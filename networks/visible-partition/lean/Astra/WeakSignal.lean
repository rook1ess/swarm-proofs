module

public import Astra.BoundaryCurve

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

theorem scale_slope : S.slopeBound ≤ S.r^2*qreal L^2 := by
  have hp := S.hr.1
  have hq := qpos L
  have hh (x y : Msg L) : |Λ (S.link x y)| ≤ S.r^2*qreal L^2 := by
    rw [abs_of_nonneg (Λ_nonneg (S.link_pos x y)),← mul_pow]
    apply (Λ_upper (S.link_pos x y)).trans
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    have hl := S.link_lower x y
    have hu := S.link_upper x y
    unfold lower at hl
    unfold upper at hu
    exact abs_le.mpr ⟨by linarith [mul_pos hp (qlarge L)],by linarith⟩
  have he : |S.coupling (reveal L) (reveal L)| ≤ S.r^2*qreal L^2 :=
    evalLaw_abs _ fun x => evalLaw_abs _ (hh x)
  unfold slopeBound
  linarith [le_abs_self (S.coupling (reveal L) (reveal L)),abs_nonneg (S.coupling (reveal L) (reveal L))]

theorem weak_cub {μ : Law L} (hi : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1) :
    |S.cub t μ| ≤ S.r*qreal L*sqSignal μ := by
  rw [cub,abs_mul,abs_of_nonneg (mul_nonneg ht (pow_pos S.hr.1 3).le),
    pow_succ,← mul_assoc, mul_assoc S.r (qreal L)]
  exact mul_le_mul (mul_le_of_le_one_left S.hr.1.le hr) (skew_bound hi) (abs_nonneg _) S.hr.1.le

theorem weak_quadratic {μ : Balanced L} {z : ℝ}
    (hq : 5 ≤ qreal L) (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hi : Invariant μ.val)
    (hr : t*S.r^2 ∈ Set.Icc (1/2 : ℝ) 1)
    (hx : envelope L * sqSignal μ.val ≤ 1)
    (hx' : 6*(envelope L)^3 * sqSignal μ.val ≤ 1/32)
    (hs : S.r*qreal L ≤ 1/(32*(2+qreal L/2))) :
    S.lin t μ.val + sqSignal μ.val^2/16-z/8 ≤ sqSignal (S.bpLaw ht μ.property) := by
  have hu : sqSignal μ.val/2 ≤ S.lin t μ.val := by
    unfold lin
    linarith [mul_le_mul_of_nonneg_right hr.1 (signal_nonneg μ.val)]
  have hv := (S.weak_cub hi ht hr.2).trans
    (mul_le_mul_of_nonneg_right hs (signal_nonneg μ.val))
  have h₁ := bound_second_terms (K := 0) (signal_nonneg μ.val) hu (S.lin_range ht hr.2).2 hq
    (S.cub_le hi ht hr.2) hz.1 (by simpa using hv) (by norm_num)
  have h₂ := S.expansion hi μ.property ht hr.2 hx
  have h₃ := mul_le_mul_of_nonneg_right hx' (sq_nonneg (sqSignal μ.val))
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ qreal L - 1 by linarith)
    (sq_nonneg (sqSignal μ.val))
  apply le_of_mul_le_mul_left _ (qlarge L)
  linarith [mul_le_mul_of_nonneg_left h₁ (qlarge L).le]

theorem weak_instability (hq : 5 ≤ qreal L) :
    ∃ d : ℝ, 0 < d ∧ ∀ S : Sym L, S.r*qreal L ≤ 1/(32*(2+qreal L/2)) →
      ∀ (ε t z : ℝ), ∀ ht : 0 ≤ t, ∀ hz : z ∈ Set.Icc (0 : ℝ) 1,
      0 < ε → ε ≤ 1/2 → t*S.r^2 = 1-ε → z = 16*ε^2 →
      ∀ μ : Balanced L, S.noisy ht hz μ = μ → Invariant μ.val → d < sqSignal μ.val := by
  obtain ⟨d₁,h₁,h₁'⟩ := chooseSmall (envelope L) zero_lt_one
  obtain ⟨d₂,h₂,h₂'⟩ := chooseSmall (6*(envelope L)^3) (by norm_num : (0:ℝ)<1/32)
  refine ⟨min (1/4) (min d₁ d₂),by positivity,?_⟩
  intro S hs ε t z ht hz he hu hr hze μ hf hi
  by_contra! hx
  simp only [le_min_iff] at hx
  have hn := signal_nonneg μ.val
  have ht' : t*S.r^2 ∈ Set.Icc (1/2 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hc := S.weak_quadratic hq ht hz hi ht' (h₁' _ hn hx.2.1) (h₂' _ hn hx.2.2) hs
  exact second_impossible hx.1 hn he hz (by unfold lin; rw [hr]) hze (S.noisy_signal ht hz hf) hc

end Astra.Sym
