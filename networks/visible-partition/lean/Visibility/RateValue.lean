module
public import Visibility.RateLevel

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The penalized difference of two prices: continuity, an upper bound, the slope in
the density, and the value for networks without side information.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u

section scalar
variable {u u₁ u₂ v v₁ v₂ : ℝ → ℝ} {A B q h C₃ H : ℝ}

theorem Price.lip (p : Price v v₁ v₂ B) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |v a-v c| ≤ B*|a-c| := by
  wlog h : c ≤ a generalizing a c
  · rw [abs_sub_comm,abs_sub_comm a c]
    exact this hc ha (le_of_not_ge h)
  have h₁ := p.tangent hc ha
  have h₂ := p.tangent ha hc
  have h₃ := mul_nonneg (p.low c hc) (sub_nonneg.mpr h)
  have h₄ := mul_le_mul_of_nonneg_right (p.high a ha) (sub_nonneg.mpr h)
  rw [abs_of_nonneg (by linarith only [h₂,h₃] : 0 ≤ v a-v c),abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [h₁,h₄]

/-- The averaged price is at least the price at the averaged strength. -/
theorem Price.jensen (p : Price v v₁ v₂ B) (hh : 0 ≤ h) : v (moment 1*h) ≤ avg v h := by
  have hκ := moment_pos 1 (by norm_num)
  have i₁ : Integrable (fun y => exp (1*y)) soft := exp_soft (by norm_num)
  let c := moment 1*h
  have i₂ : Integrable (fun y => v₁ c*h*exp (1*y)) soft := i₁.const_mul _
  have i₃ : Integrable (fun _ : ℝ => v c-v₁ c*c) soft := integrable_const _
  have h₁ : ∫ y, (v₁ c*h*exp (1*y)+(v c-v₁ c*c)) ∂soft = v c := by
    rw [integral_add i₂ i₃,integral_const_mul,integral_const,probReal_univ,one_smul]
    change v₁ c*h*moment 1+(v c-v₁ c*(moment 1*h)) = v c
    ring
  change v c ≤ _
  rw [← h₁]
  apply integral_mono (i₂.add i₃) (p.value_int hh)
  intro y
  have h₂ := p.tangent (a := h*exp y) (c := c) (by positivity) (by positivity)
  change v₁ c*h*exp (1*y)+(v c-v₁ c*c) ≤ v (h*exp y)
  rw [one_mul]
  linarith only [h₂]

theorem Price.avg_lip (p : Price v v₁ v₂ B) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |avg v a-avg v c| ≤ B*moment 1*|a-c| := by
  have i₁ : Integrable (fun y => exp (1*y)) soft := exp_soft (by norm_num)
  unfold avg
  rw [← integral_sub (p.value_int ha) (p.value_int hc)]
  apply abs_integral_le_integral_abs.trans
  have h₁ : ∫ y, B*|a-c| * exp (1*y) ∂soft = B*moment 1*|a-c| := by
    rw [integral_const_mul]
    change B*|a-c| * moment 1 = _
    ring
  rw [← h₁]
  apply integral_mono ((p.value_int ha).sub (p.value_int hc)).abs (i₁.const_mul _)
  intro y
  have h₂ := p.lip (a := a*exp y) (c := c*exp y) (by positivity) (by positivity)
  rw [← sub_mul,abs_mul,abs_of_pos (exp_pos y)] at h₂
  change |v (a*exp y)-v (c*exp y)| ≤ B*|a-c| * exp (1*y)
  rw [one_mul]
  linarith only [h₂]

theorem avg_zero (v : ℝ → ℝ) : avg v 0 = v 0 := by
  unfold avg
  simp only [zero_mul]
  rw [integral_const,probReal_univ,one_smul]

/-- The strength zero is never a maximum when the reward is steep. -/
theorem start_false (pu : Price u u₁ u₂ B) (pv : Price v v₁ v₂ B) (hq : 0 < q) (hC : 0 ≤ C₃)
    (hA : 2*(B*moment 1+C₃) < √A) (hH : 0 < H)
    (hm : ∀ h', 0 ≤ h' → h' ≤ H →
      profile u v (reward A q) C₃ h' ≤ profile u v (reward A q) C₃ 0) : False := by
  have hκ := moment_pos 1 (by norm_num)
  let x := min (q^4) (min H 1)
  have hx : 0 < x := lt_min (by positivity) (lt_min hH one_pos)
  have hx₁ : x ≤ q^4 := min_le_left _ _
  have hx₂ : x ≤ H := (min_le_right _ _).trans (min_le_left _ _)
  have hx₃ : x ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := hm x hx.le hx₂
  have h₂ := reward_start (A := A) hq hx.le hx₁
  have h₃ := pu.tangent (a := moment 1*x) (c := 0) (by positivity) le_rfl
  have h₄ := mul_nonneg (pu.low 0 le_rfl) (show 0 ≤ moment 1*x-0 by rw [sub_zero];positivity)
  have h₅ := (le_abs_self _).trans (pv.avg_lip hx.le le_rfl)
  rw [avg_zero,sub_zero,abs_of_pos hx] at h₅
  unfold profile at h₁
  rw [mul_zero,avg_zero,reward_zero hq] at h₁
  have h₆ : C₃*x^2 ≤ C₃*x := by
    apply mul_le_mul_of_nonneg_left _ hC
    have := mul_le_mul_of_nonneg_left hx₃ hx.le
    linarith only [this]
  have h₇ := mul_lt_mul_of_pos_right hA hx
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
end scalar

variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] (M : SBM L) {J : Type*} [Fintype J]
  {Z : Type*} [Fintype Z] (W : Side L J) (H : Side L Z) (σ : Bool) (A δ : ℝ) (N : ℕ)
  (C₃ B₀ X₀ κ₀ : ℝ) (a c : ℕ) [NeZero a] [NeZero c] {d b T t h s : ℝ}

/-- The penalized difference of the two prices. -/
def value (t h : ℝ) :=
  priceGraph M W H a t (moment 1*h)-avg (priceGraph M W H c t) h+bonus σ A δ N a c t h-
    C₃*h^2-bar (B₀*t+κ₀-X₀)

variable (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

include hd hw in
omit [Nonempty L] in
theorem price_gap (sm : Small (t/a) b) (sm' : Small (t/c) b) (hh : 0 ≤ h) :
    priceGraph M W H a t (moment 1*h)-avg (priceGraph M W H c t) h ≤ 2*(t*coinCap d b) := by
  have hκ := moment_pos 1 (by norm_num)
  have h₁ := (clock_price M W H sm' (fun x i => (hw x i).2)).jensen hh
  have h₂ := (le_abs_self _).trans (price_start M W H hd hw sm sm' (z := moment 1*h) (by positivity))
  linarith only [h₁,h₂]

omit [DecidableEq L] [Nonempty L] in
/-- The value, as a function of the strength alone. -/
theorem value_profile (t h : ℝ) : value M W H σ A δ N C₃ B₀ X₀ κ₀ a c t h =
    profile (priceGraph M W H a t) (priceGraph M W H c t) (reward A (grade (lower σ a c))) C₃ h+
      (rank δ N (upper σ a c)-A*grade (lower σ a c)^4*(1+t)-bar (B₀*t+κ₀-X₀)) := by
  unfold value profile
  rw [bonus_eq,fine]
  ring

variable {A δ N C₃}

theorem lower_pos : 0 < lower σ a c := by
  cases σ
  · exact Nat.pos_of_ne_zero (NeZero.ne c)
  · exact Nat.pos_of_ne_zero (NeZero.ne a)

include hd hw in
omit [Nonempty L] in
theorem value_upper (sm : Small (t/a) b) (sm' : Small (t/c) b) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hC : 0 < C₃) (hA : 16 ≤ A) (hA' : 2048/C₃ ≤ A) :
    value M W H σ A δ N C₃ B₀ X₀ κ₀ a c t h ≤ 2*(t*coinCap d b)-A*grade (lower σ a c)^4/2-
      C₃/2*h^2-bar (B₀*t+κ₀-X₀)+rank δ N (upper σ a c) := by
  have h₁ := price_gap M W H a c hd hw sm sm' hh
  have h₂ := reward_le hC hA hA' (grade_pos (lower_pos σ a c)) hh
  have h₃ : 0 ≤ A*grade (lower σ a c)^4*t := by
    have : 0 ≤ A := by linarith only [hA]
    have := grade_nonneg (lower σ a c)
    positivity
  unfold value
  rw [bonus_eq,fine]
  linarith only [h₁,h₂,h₃]

include hd hw in
omit [Nonempty L] in
theorem price_cont {n : ℕ} [NeZero n] {t₁ T' : ℝ} (ht : 0 < t₁) (hT : T < T') (sm : Small (T'/n) b)
    (H₁ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => priceGraph M W H n p.1 (moment 1*p.2))
      (Set.Icc t₁ T ×ˢ Set.Icc 0 H₁) := by
  have hκ := moment_pos 1 (by norm_num)
  have hc := (timeCap_pos hd sm.hpos).le
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨timeCap d b,hc⟩
  · intro t ht' z hz
    have p := clock_price M W H (small_time sm ⟨ht.trans_le ht'.1,(ht'.2.trans_lt hT).le⟩)
      (fun x i => (hw x i).2)
    have h₁ := (p.first (moment 1*z) (mul_nonneg hκ.le hz.1)).continuousAt
    exact (ContinuousAt.comp (f := fun z : ℝ => moment 1*z) h₁ (by fun_prop)).continuousWithinAt
  · intro z hz
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    exact time_lip M W H hd hw (mul_nonneg hκ.le hz.1) sm
      ⟨(ht.trans_le hy.1).le,hy.2.trans_lt hT⟩ ⟨(ht.trans_le hx.1).le,hx.2.trans_lt hT⟩

include hd hw in
omit [Nonempty L] in
theorem average_cont {n : ℕ} [NeZero n] {t₁ T' : ℝ} (ht : 0 < t₁) (hT : T < T')
    (sm : Small (T'/n) b) (H₁ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => avg (priceGraph M W H n p.1) p.2)
      (Set.Icc t₁ T ×ˢ Set.Icc 0 H₁) := by
  have hκ := moment_pos 1 (by norm_num)
  have hc := (timeCap_pos hd sm.hpos).le
  have hp {t : ℝ} (ht' : t ∈ Set.Icc t₁ T) :=
    clock_price M W H (small_time sm ⟨ht.trans_le ht'.1,(ht'.2.trans_lt hT).le⟩)
      (fun x i => (hw x i).2)
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨timeCap d b,hc⟩
  · intro t ht'
    have p := hp ht'
    have hm : 0 ≤ markCap H*moment 1 := mul_nonneg p.nonneg hκ.le
    have hl : LipschitzOnWith ⟨markCap H*moment 1,hm⟩ (fun z => avg (priceGraph M W H n t) z)
        (Set.Icc 0 H₁) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq,Real.dist_eq]
      exact p.avg_lip hx.1 hy.1
    exact hl.continuousOn
  · intro z hz
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have i₁ := (hp hx).value_int hz.1
    have i₂ := (hp hy).value_int hz.1
    rw [Real.dist_eq,Real.dist_eq]
    change |(∫ v, priceGraph M W H n x (z*exp v) ∂soft)-∫ v, priceGraph M W H n y (z*exp v) ∂soft| ≤
      timeCap d b*|x-y|
    rw [← integral_sub i₁ i₂]
    apply abs_integral_le_integral_abs.trans
    have h₁ : ∫ _ : ℝ, timeCap d b*|x-y| ∂soft = timeCap d b*|x-y| := by
      rw [integral_const,probReal_univ,one_smul]
    rw [← h₁]
    apply integral_mono (i₁.sub i₂).abs (integrable_const _)
    intro v
    exact time_lip M W H hd hw (mul_nonneg hz.1 (exp_pos v).le) sm
      ⟨(ht.trans_le hy.1).le,hy.2.trans_lt hT⟩ ⟨(ht.trans_le hx.1).le,hx.2.trans_lt hT⟩

include hd hw in
omit [Nonempty L] in
theorem value_cont {t₁ T' : ℝ} (ht : 0 < t₁) (hT : T < T') (sm : Small (T'/a) b)
    (sm' : Small (T'/c) b) (H₁ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => value M W H σ A δ N C₃ B₀ X₀ κ₀ a c p.1 p.2)
      (Set.Icc t₁ T ×ˢ Set.Icc 0 H₁) := by
  have h₁ := price_cont M W H hd hw ht hT sm H₁
  have h₂ := average_cont M W H hd hw ht hT sm' H₁
  have h₃ : ContinuousOn (fun p : ℝ × ℝ => bonus σ A δ N a c p.1 p.2)
      (Set.Icc t₁ T ×ˢ Set.Icc 0 H₁) := by
    have hq := grade_pos (lower_pos σ a c)
    have g₁ : ContinuousOn (fun p : ℝ × ℝ => reward A (grade (lower σ a c)) p.2)
        (Set.Icc t₁ T ×ˢ Set.Icc 0 H₁) :=
      (reward_cont hq).comp continuous_snd.continuousOn fun p hp => hp.2.1
    have g₂ : ContinuousOn (fun p : ℝ × ℝ => A*grade (lower σ a c)^4*(1+p.1))
        (Set.Icc t₁ T ×ˢ Set.Icc 0 H₁) := by fun_prop
    have g₃ := (g₁.sub g₂).add_const (rank δ N (upper σ a c))
    refine g₃.congr fun p _ => ?_
    rw [bonus_eq,fine]
    rfl
  have h₄ : Continuous (fun p : ℝ × ℝ => C₃*p.2^2) := by fun_prop
  have h₅ : Continuous (fun p : ℝ × ℝ => bar (B₀*p.1+κ₀-X₀)) := by unfold bar;fun_prop
  exact (((h₁.sub h₂).add h₃).sub h₄.continuousOn).sub h₅.continuousOn

include hd hw in
omit [Nonempty L] in
/-- The slope of the value in the density. -/
theorem value_deriv (ht : t ∈ Set.Ioo (0:ℝ) T) (sm : Small (T/a) b) (sm' : Small (T/c) b)
    (hh : 0 ≤ h) :
    HasDerivAt (fun v => value M W H σ A δ N C₃ B₀ X₀ κ₀ a c v h)
      (clockSlope M W H a t (moment 1*h)-(∫ y, clockSlope M W H c t (h*exp y) ∂soft)-
        A*grade (lower σ a c)^4-2*max 0 (B₀*t+κ₀-X₀)*B₀) t := by
  have hκ := moment_pos 1 (by norm_num)
  have h₁ := time_deriv M W H hd hw (mul_nonneg hκ.le hh) ht sm
  have h₂ := avg_time_deriv M W H hd hw hh ht sm'
  have h₃ : HasDerivAt (fun v : ℝ => A*grade (lower σ a c)^4*(1+v)) (A*grade (lower σ a c)^4) t := by
    have := ((hasDerivAt_id t).const_add 1).const_mul (A*grade (lower σ a c)^4)
    simpa using this
  have h₄ : HasDerivAt (fun v : ℝ => B₀*v+κ₀-X₀) B₀ t := by
    have := (((hasDerivAt_id t).const_mul B₀).add_const κ₀).sub_const X₀
    simpa using this
  have h₅ := (bar_deriv (B₀*t+κ₀-X₀)).comp t h₄
  have h₆ := ((((h₁.sub h₂).add (((hasDerivAt_const t (reward A (grade (lower σ a c)) h)).sub h₃).add_const
    (rank δ N (upper σ a c)))).sub_const (C₃*h^2)).sub h₅)
  refine HasDerivAt.congr_deriv (h₆.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)) ?_
  · change priceGraph M W H a v (moment 1*h)-avg (priceGraph M W H c v) h+bonus σ A δ N a c v h-
        C₃*h^2-bar (B₀*v+κ₀-X₀) =
      priceGraph M W H a v (moment 1*h)-avg (priceGraph M W H c v) h+
        (reward A (grade (lower σ a c)) h-A*grade (lower σ a c)^4*(1+v)+rank δ N (upper σ a c))-
        C₃*h^2-bar (B₀*v+κ₀-X₀)
    rw [bonus_eq,fine]
  · ring

omit [DecidableEq L] [Nonempty L] in
/-- Networks without side information and without the clock. -/
theorem value_base (t : ℝ) :
    value M (Side.empty L) H σ A δ N C₃ B₀ X₀ 0 a c t 0 =
      M.entropy a t-M.entropy c t-A*grade (lower σ a c)^4*(1+t)+rank δ N (upper σ a c)-
        bar (B₀*t-X₀) := by
  have hp (n : ℕ) [NeZero n] : priceGraph M (Side.empty L) H n t 0 = M.entropy n t := by
    rw [clock_zero,← Side.empty_entropy]
    rfl
  unfold value
  rw [mul_zero,avg_zero,hp,hp,bonus_eq,fine,reward_zero (grade_pos (lower_pos σ a c)),add_zero]
  ring

end Rate
end Visibility
