module
public import Visibility.RateError
public import Visibility.GroupsStatement

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
The upper half of the limit of the relative entropy per vertex, when every vertex
carries an independent output of a fixed channel. The increments over one vertex
are averaged over a short interval of strengths of the marks. On average the
window is small, so the laws of the messages are nearly steady.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow

theorem root_line {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) : √x ≤ e/2+x/(2*e) := by
  have h₁ : e/2+x/(2*e) = (e^2+x)/(2*e) := by
    field_simp
  rw [h₁,le_div_iff₀ (by positivity)]
  have h₂ := sq_sqrt hx
  nlinarith only [h₂,sq_nonneg (√x-e)]

/-- Windows are small on average over an interval of strengths. -/
theorem mean_jump {S K a B ε : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s ≤ a ∧ ∃ N : ℝ, 0 < N ∧ ∀ n : ℝ, N ≤ n → ∀ v v₁ v₂ J : ℝ → ℝ,
      Price v v₁ v₂ B → ContinuousOn J (Set.Icc a (2*a)) →
      (∀ z ∈ Set.Icc a (2*a), J z ≤ S+K*window v₁ v₂ n z s) →
      ∫ z in a..2*a, J z ≤ a*(S+ε) := by
  let e := ε/(2*(K+1))
  have he : 0 < e := by unfold e;positivity
  let s := min a (a*ε/(8*(K*B^2+1)))
  have hs : 0 < s := lt_min ha (by positivity)
  have hsa : s ≤ a := min_le_left _ _
  let Q := a*K*(s+B)/s^2+K*(a+B)/(2*e)
  have hQ : 0 ≤ Q := by unfold Q;positivity
  refine ⟨s,hs,hsa,(Q+1)/(a*ε/2),by positivity,?_⟩
  intro n hn v v₁ v₂ J p hJ hw
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h2a : a ≤ 2*a := by linarith only [ha]
  have hpos {z : ℝ} (hz : z ∈ Set.Icc a (2*a)) : 0 ≤ z ∧ 0 ≤ z+s ∧ 0 ≤ z-s :=
    ⟨by linarith only [hz.1,ha],by linarith only [hz.1,ha,hs],by linarith only [hz.1,hsa]⟩
  let m := fun z => (S+K*(e/2+(s+B)/(n*s^2)))+(K/(2*e*n)*(1+v₂ z)+K*B*(v₁ (z+s)-v₁ (z-s)))
  let F := fun z => (S+K*(e/2+(s+B)/(n*s^2)))*z+(K/(2*e*n)*(z+v₁ z)+K*B*(v (z+s)-v (z-s)))
  have hF (z : ℝ) (hz : z ∈ Set.Icc a (2*a)) : HasDerivAt F (m z) z := by
    obtain ⟨g₀,g₁,g₂⟩ := hpos hz
    have f₁ := (p.first _ g₁).comp z ((hasDerivAt_id z).add_const s)
    have f₂ := (p.first _ g₂).comp z ((hasDerivAt_id z).sub_const s)
    have f₃ := (((hasDerivAt_id z).add (p.second z g₀)).const_mul (K/(2*e*n))).add
      ((f₁.sub f₂).const_mul (K*B))
    have f₄ := ((hasDerivAt_id z).const_mul (S+K*(e/2+(s+B)/(n*s^2)))).add f₃
    refine HasDerivAt.congr_deriv f₄ ?_
    change (S+K*(e/2+(s+B)/(n*s^2)))*1+(K/(2*e*n)*(1+v₂ z)+K*B*(v₁ (z+s)*1-v₁ (z-s)*1)) = m z
    unfold m
    ring
  have hm : ContinuousOn m (Set.Icc a (2*a)) := by
    intro z hz
    obtain ⟨g₀,g₁,g₂⟩ := hpos hz
    have f₁ := ContinuousAt.comp (f := fun z => z+s) (p.second _ g₁).continuousAt (by fun_prop)
    have f₂ := ContinuousAt.comp (f := fun z => z-s) (p.second _ g₂).continuousAt (by fun_prop)
    have f₃ := p.cont.continuousAt (x := z)
    exact (continuousAt_const.add (((continuousAt_const.add f₃).const_mul _).add
      ((f₁.sub f₂).const_mul _))).continuousWithinAt
  have key (z : ℝ) (hz : z ∈ Set.Icc a (2*a)) : J z ≤ m z := by
    obtain ⟨g₀,g₁,g₂⟩ := hpos hz
    let Δ := v₁ (z+s)-v₁ (z-s)
    have d₀ : 0 ≤ Δ := sub_nonneg.mpr (p.mono g₂ (by linarith only [hs]))
    have d₁ : Δ ≤ B := by linarith only [p.high _ g₁,p.low _ g₂]
    have w₁ : √((1+v₂ z)/n) ≤ e/2+(1+v₂ z)/(2*e*n) := by
      have := p.curve z g₀
      apply (root_line (by positivity) he).trans_eq
      rw [div_div (1+v₂ z) n,mul_comm n]
    have w₂ : Δ^2 ≤ B*Δ := by
      have := mul_le_mul_of_nonneg_right d₁ d₀
      linarith only [this]
    have w₃ : (s+Δ)/(n*s^2) ≤ (s+B)/(n*s^2) :=
      div_le_div_of_nonneg_right (by linarith only [d₁]) (by positivity)
    have w₄ : window v₁ v₂ n z s ≤ e/2+(1+v₂ z)/(2*e*n)+(B*Δ+(s+B)/(n*s^2)) :=
      add_le_add w₁ (add_le_add w₂ w₃)
    have w₅ := mul_le_mul_of_nonneg_left w₄ hK
    apply (hw z hz).trans
    have w₆ : K*((1+v₂ z)/(2*e*n)) = K/(2*e*n)*(1+v₂ z) := by ring
    change _ ≤ (S+K*(e/2+(s+B)/(n*s^2)))+(K/(2*e*n)*(1+v₂ z)+K*B*Δ)
    linarith only [w₅,w₆]
  have h₁ := intervalIntegral.integral_mono_on h2a (hJ.intervalIntegrable_of_Icc h2a)
    (hm.intervalIntegrable_of_Icc (μ := volume) h2a) key
  have h₂ : ∫ z in a..2*a, m z = F (2*a)-F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hm.intervalIntegrable_of_Icc h2a)
    intro z hz
    rw [Set.uIcc_of_le h2a] at hz
    exact hF z hz
  apply h₁.trans
  rw [h₂]
  obtain ⟨g₀,g₁,g₂⟩ := hpos (z := 2*a) ⟨h2a,le_rfl⟩
  obtain ⟨f₀,f₁,f₂⟩ := hpos (z := a) ⟨le_rfl,h2a⟩
  have t₁ : v (2*a+s)-v (2*a-s) ≤ B*(2*s) := by
    have := (le_abs_self _).trans (p.lip g₁ g₂)
    have e' : |2*a+s-(2*a-s)| = 2*s := by
      rw [show 2*a+s-(2*a-s) = 2*s by ring,abs_of_pos (by positivity)]
    rwa [e'] at this
  have t₂ : 0 ≤ v (a+s)-v (a-s) := by
    have h₃ := p.tangent f₁ f₂
    have h₄ := mul_nonneg (p.low _ f₂) (show 0 ≤ a+s-(a-s) by linarith only [hs])
    linarith only [h₃,h₄]
  have t₃ : v₁ (2*a)-v₁ a ≤ B := by linarith only [p.high _ g₀,p.low _ f₀]
  have b₁ : K*e/2 ≤ ε/4 := by
    have : K*e*(2*(K+1)) = K*ε := by unfold e;field_simp
    have h₃ : K*e ≤ ε/2 := by
      unfold e
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hε]
    linarith only [h₃]
  have b₂ : K*B*(B*(2*s)) ≤ a*ε/4 := by
    have h₃ : s ≤ a*ε/(8*(K*B^2+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₃
    nlinarith only [h₃,hs]
  have b₃ : Q/n ≤ a*ε/2 := by
    rw [div_le_iff₀ hn₀]
    rw [div_le_iff₀ (by positivity)] at hn
    linarith only [hn]
  have b₄ : Q/n = a*(K*((s+B)/(n*s^2)))+K/(2*e*n)*(a+B) := by
    unfold Q
    field_simp
  have b₅ : K/(2*e*n)*(2*a+v₁ (2*a)-(a+v₁ a)) ≤ K/(2*e*n)*(a+B) :=
    mul_le_mul_of_nonneg_left (by linarith only [t₃]) (by positivity)
  have b₆ : K*B*((v (2*a+s)-v (2*a-s))-(v (a+s)-v (a-s))) ≤ K*B*(B*(2*s)) :=
    mul_le_mul_of_nonneg_left (by linarith only [t₁,t₂]) (by positivity)
  have b₇ := mul_le_mul_of_nonneg_left b₁ ha.le
  change (S+K*(e/2+(s+B)/(n*s^2)))*(2*a)+(K/(2*e*n)*(2*a+v₁ (2*a))+K*B*(v (2*a+s)-v (2*a-s)))-
    ((S+K*(e/2+(s+B)/(n*s^2)))*a+(K/(2*e*n)*(a+v₁ a)+K*B*(v (a+s)-v (a-s)))) ≤ a*(S+ε)
  linarith only [b₂,b₃,b₄,b₅,b₆,b₇]

universe u
variable {L : Type u} [Fintype L]

/-- Away from the steady laws the potential is paid by the size of the error. -/
theorem near_steady {Y : Type*} [Fintype Y] (W : Side L Y) (M : SBM L) {t d b r ε : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d) (hb : d ≤ b) (hr : 1 < r) (hε : 0 < ε) {x : M.Domain}
    (hx : ∀ y, W.Steady M ht y → W.potential M t y.val ≤ W.potential M t x.val) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : M.Domain, W.potential M t y.val ≤
      W.potential M t x.val+ε+K*radius (errorMap M W ht y.val) hd b r ^ 2 := by
  let F := fun y : M.Domain => W.potential M t y.val-W.potential M t x.val
  let G := fun (_ : Unit) (y : M.Domain) => radius (gap y.val (W.operator M ht y).val) hd b r ^ 2
  have hF : Continuous F :=
    ((W.potential_cont M ht).comp continuous_subtype_val).sub continuous_const
  have hG : ∀ i, Continuous (G i) := fun _ => ((Side.gap_cont hd hb hr).comp
    (continuous_subtype_val.prodMk (continuous_subtype_val.comp (W.operator_cont M ht)))).pow 2
  have hz : ∀ y, (∀ i, G i y = 0) → F y ≤ 0 := by
    intro y hy
    have h₁ : radius (gap y.val (W.operator M ht y).val) hd b r = 0 := pow_eq_zero_iff two_ne_zero |>.mp (hy ())
    have h₂ := radius_zero _ hd hb hr.le h₁
    have h₃ : W.operator M ht y = y := by
      apply Subtype.ext
      apply Star.ext_law
      intro f
      have := congrArg (fun D : Dual L => D f) h₂
      change gap y.val (W.operator M ht y).val f = 0 at this
      rw [gap_eval] at this
      change ∫ u, f u ∂(W.operator M ht y).val.toMeasure = ∫ u, f u ∂y.val.toMeasure
      linarith only [this]
    exact sub_nonpos.mpr (hx y h₃)
  obtain ⟨s,K,hK,h⟩ := compact_tests hF hG (fun _ _ => sq_nonneg _) hz hε
  refine ⟨K,hK,fun y => ?_⟩
  have h₁ := h y
  have h₂ : ∑ i ∈ s, G i y ≤ radius (gap y.val (W.operator M ht y).val) hd b r ^ 2 := by
    have := Finset.sum_le_univ_sum_of_nonneg (s := s) (f := fun i => G i y) fun _ => sq_nonneg _
    rwa [Fintype.sum_unique] at this
  have h₃ := mul_le_mul_of_nonneg_left h₂ hK.le
  rw [error_gap M W ht y.property]
  change W.potential M t y.val-W.potential M t x.val ≤ _ at h₁
  change _ ≤ _+ε+K*radius (gap y.val (W.operator M ht y).val) hd b r ^ 2
  linarith only [h₁,h₃]

variable [DecidableEq L] [Nonempty L] {M : SBM L} {d b t z r : ℝ}

omit [Nonempty L] in
/-- The laws of the messages are steady up to the loss and the strength of the marks. -/
theorem error_loss {Y Z : Type*} [Fintype Y] [Fintype Z] (W : Side L Y) (H : Side L Z) {n : ℕ}
    [NeZero n] (sm : Small (t/n) b) (ht : 0 < t) (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hu : ∀ a i, M.kernel a i ≤ b) (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    radius (errorMap M W ht.le (clockLaw M W H n t z)) hd b r ^ 2 ≤
      2*clockLoss M W H sm hu ht z hd r+2*(3*exp 1*b*z)^2 := by
  let x := clockLaw M W H n t z
  have hx : M.HasPrior x := clock_prior M W H n t z
  have h₁ := pulse_movement W H hd hb hr (M.updateLaw ht.le hx) le_rfl hz hz₁
  rw [sub_zero] at h₁
  have h₂ := triangular hd hb hr x (clockBP M W H ht.le hx z) (clockBP M W H ht.le hx 0)
  change radius (gap (clockBP M W H ht.le hx z) (clockBP M W H ht.le hx 0)) hd b r ≤ _ at h₁
  rw [clock_bp_initial] at h₂ h₁
  rw [error_gap M W ht.le hx]
  have hq := ReplicaMetric.clock_dispersion_nonneg M W H sm hu hz hd hb.le hr.le
  have h₃ : radius (gap x (clockBP M W H ht.le hx z)) hd b r ^ 2 ≤ clockLoss M W H sm hu ht z hd r := by
    change radius (clockResidual M W H n ht.le z) hd b r ^ 2 ≤ |_|+(_+_)
    have := abs_nonneg (clockSlope M W H n t z-M.H (clockLaw M W H n t z))
    linarith only [this,hq]
  have h₄ : radius (gap x (W.update M ht.le hx)) hd b r ≤
      radius (gap x (clockBP M W H ht.le hx z)) hd b r+3*exp 1*b*z := by linarith only [h₁,h₂]
  have h₅ := (pow_le_pow_left₀ (radius_nonneg _ hd hb.le hr.le) h₄ 2).trans
    (Contact.square_add _ _)
  linarith only [h₃,h₅]

/-- The total price, averaged over an interval of strengths. -/
def totalMean (M : SBM L) {Y Z : Type*} [Fintype Y] [Fintype Z] (W : Side L Y) (H : Side L Z)
    (t a : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    n*∫ z in a..2*a, priceGraph M W H n t z
  else 0

omit [DecidableEq L] [Nonempty L] in
theorem total_mean {Y Z : Type*} [Fintype Y] [Fintype Z] (W : Side L Y) (H : Side L Z) (t a : ℝ)
    (n : ℕ) [NeZero n] : totalMean M W H t a n = n*∫ z in a..2*a, priceGraph M W H n t z := by
  rw [totalMean,dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n))]

/-- The averaged increments are at most the largest potential of a steady law. -/
theorem increment_steady (M : SBM L) {Y : Type} [Fintype Y] (W : Side L Y) {ε : ℝ} (ht : 0 < t)
    (hε : 0 < ε) {x : M.Domain}
    (hx : ∀ y, W.Steady M ht.le y → W.potential M t y.val ≤ W.potential M t x.val) :
    ∃ (I : Type u) (_ : Fintype I) (R : I → Side L Bool) (a : ℝ), 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      totalMean M W (simultaneous R) t a (n+1)-totalMean M W (simultaneous R) t a n ≤
        a*(W.potential M t x.val+ε) := by
  obtain ⟨d₀,b₀,hd₀,_,hw₀⟩ := M.two_sided_bound
  let d := min d₀ (1/2)
  let b := max b₀ 2
  have hd : 0 < d := lt_min hd₀ (by norm_num)
  have hd₁ : d ≤ 1/2 := min_le_right _ _
  have hb₂ : 2 ≤ b := le_max_right _ _
  have hdb : d < b := by linarith only [hd₁,hb₂]
  have hb₁ : 1 ≤ b := by linarith only [hb₂]
  have hb : 0 < b := by linarith only [hb₂]
  have hw (a i) : M.kernel a i ∈ Set.Icc d b :=
    ⟨(min_le_left _ _).trans (hw₀ a i).1,(hw₀ a i).2.trans (le_max_left _ _)⟩
  have hu (a i) := (hw a i).2
  obtain ⟨r,hr,hp,_⟩ := radius_choice hd hdb.le
  obtain ⟨D₀,_,hD₀⟩ := W.direct_bound
  have hW := bounded_moments W hD₀
  have hD : 0 < exp (2*D₀) := exp_pos _
  obtain ⟨Q,R,C,hC,_,hc⟩ := tuned_control.{u,0} M hD.le ht zero_le_one hd
    (by linarith only [hd₁]) (by linarith only [hb₂]) hr hp hw
  have hε₅ : 0 < ε/5 := by positivity
  obtain ⟨K₁,hK₁,hnear⟩ := near_steady W M ht.le hd hdb.le hr hε₅ hx
  obtain ⟨B₁,hB₁,hj⟩ := jump_window hdb.le hr hD.le ht hC hc hε₅
  let H := simultaneous R
  let P := W.potential M t x.val
  let E := 2*B₁+36*K₁*(exp 1*b)^2
  have hE : 0 < E := by unfold E;positivity
  let a := min (1/2) (ε/5/E)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1/2 := min_le_left _ _
  have ha₂ : E*a ≤ ε/5 := by
    have : a ≤ ε/5/E := min_le_right _ _
    rw [le_div_iff₀ hE] at this
    linarith only [this]
  obtain ⟨s,hs,hsa,N,_,hmean⟩ := mean_jump (S := P+3*(ε/5)) (K := B₁+2*K₁*C) (a := a)
    (B := markCap H) (ε := ε/5) (by positivity) ha (norm_nonneg _) hε₅
  refine ⟨Q,inferInstance,R,a,ha,?_⟩
  filter_upwards [hj,(tendsto_add_atTop_nat 1).eventually hc,small_eventually ht hb₁,
    eventually_ge_atTop ⌈N⌉₊] with n h₁ h₂ h₃ h₄
  have : NeZero n := ⟨(Nat.cast_pos.mp h₃.1).ne'⟩
  have sm := h₃.2
  have sm' := nextSmall sm ht
  have hpos {z : ℝ} (hz : z ∈ Set.Icc a (2*a)) : 0 ≤ z := ha.le.trans hz.1
  have h2a : a ≤ 2*a := by linarith only [ha]
  have c₀ : ContinuousOn (priceGraph M W H n t) (Set.Icc a (2*a)) := fun z hz =>
    ((clock_price M W H sm hu).first z (hpos hz)).continuousAt.continuousWithinAt
  have c₁ : ContinuousOn (priceGraph M W H (n+1) t) (Set.Icc a (2*a)) := fun z hz =>
    ((clock_price M W H sm' hu).first z (hpos hz)).continuousAt.continuousWithinAt
  have c₂ : ContinuousOn (priceJump M W H n t) (Set.Icc a (2*a)) :=
    (c₁.const_smul ((n+1:ℕ):ℝ)).sub (c₀.const_smul (n:ℝ))
  have he : ((n+1:ℕ):ℝ)*(∫ z in a..2*a, priceGraph M W H (n+1) t z)-
      n*(∫ z in a..2*a, priceGraph M W H n t z) = ∫ z in a..2*a, priceJump M W H n t z := by
    have i₁ := (c₁.intervalIntegrable_of_Icc (μ := volume) h2a).const_mul ((n+1:ℕ):ℝ)
    have i₀ := (c₀.intervalIntegrable_of_Icc (μ := volume) h2a).const_mul (n:ℝ)
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i₁ i₀]
    rfl
  change totalMean M W H t a (n+1)-totalMean M W H t a n ≤ _
  rw [total_mean,total_mean,he]
  have hN : N ≤ ((n+1:ℕ):ℝ) := (Nat.le_ceil N).trans (Nat.cast_le.mpr (h₄.trans (Nat.le_succ n)))
  have h := hmean ((n+1:ℕ):ℝ) hN _ _ _ _ (clock_price M W H sm' hu) c₂ fun z hz => by
    have hz₀ := hpos hz
    have hz₁ : z ≤ 1 := by linarith only [hz.2,ha₁]
    have hsz := hsa.trans hz.1
    let X := windowSize M W H sm' hu z s
    have j : priceJump M W H n t z ≤ W.potential M t (clockLaw M W H (n+1) t z)+ε/5+B₁*(X+z) :=
      h₁ t ht le_rfl sm W hW z s hs hsz hz₁
    have l : clockLoss M W H sm' hu ht z hd r ≤ C*X := h₂ t ht le_rfl sm' W hW z s hs hsz hz₁
    have q := hnear ⟨clockLaw M W H (n+1) t z,clock_prior M W H (n+1) t z⟩
    have e := error_loss W H sm' ht hd hdb hr hu hz₀ hz₁
    have q' : W.potential M t (clockLaw M W H (n+1) t z) ≤
        P+ε/5+K₁*(2*(C*X)+2*(3*exp 1*b*z)^2) := by
      apply q.trans
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hK₁.le
      linarith only [e,l]
    have z₁ : B₁*z ≤ B₁*(2*a) := mul_le_mul_of_nonneg_left hz.2 hB₁.le
    have z₂ : z^2 ≤ 2*a := by
      have g₁ := pow_le_pow_left₀ hz₀ hz.2 2
      have g₂ := mul_le_mul_of_nonneg_left ha₁ ha.le
      linarith only [g₁,g₂]
    have z₃ : K₁*(2*(3*exp 1*b*z)^2) ≤ 36*K₁*(exp 1*b)^2*a := by
      have := mul_le_mul_of_nonneg_left z₂ (show 0 ≤ 18*K₁*(exp 1*b)^2 by positivity)
      linarith only [this]
    have z₄ : E*a = B₁*(2*a)+36*K₁*(exp 1*b)^2*a := by unfold E;ring
    change priceJump M W H n t z ≤ P+3*(ε/5)+(B₁+2*K₁*C)*X
    linarith only [j,q',z₁,z₃,z₄,ha₂]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ ha.le
  change P+3*(ε/5)+ε/5 ≤ P+ε
  linarith only [hε]

end Rate

namespace Side
open Real MeasureTheory MarkFlow ReplicaMetric SBM GraphKL
variable {L : Type*} [Fintype L] {Y : Type} [Fintype Y]

/-- For a fixed channel the relative entropy per vertex is asymptotically at most
the potential of a steady law. -/
theorem upper_limit (W : Side L Y) (M : SBM L) : W.UpperLimit M := by
  intro t ε ht hε
  classical
  have : Nonempty L := M.inhabited
  obtain ⟨x,hx,hmax⟩ := W.max_steady M ht.le
  obtain ⟨d,b,_,hb,hw⟩ := M.two_sided_bound
  obtain ⟨I,_,R,a,ha,h⟩ := Rate.increment_steady M W ht (half_pos hε) hmax
  filter_upwards [increment_upper (ε := a*(ε/2)) (by positivity) h,small_eventually ht hb]
    with n h₁ h₂
  refine ⟨x,hx,?_⟩
  have : NeZero n := ⟨(Nat.cast_pos.mp h₂.1).ne'⟩
  let H := simultaneous R
  have p := Rate.clock_price M W H h₂.2 fun a i => (hw a i).2
  rw [Rate.total_mean,mul_div_cancel_left₀ _ h₂.1.ne'] at h₁
  have h2a : a ≤ 2*a := by linarith only [ha]
  have hc : ContinuousOn (priceGraph M W H n t) (Set.Icc a (2*a)) := fun z hz =>
    (p.first z (ha.le.trans hz.1)).continuousAt.continuousWithinAt
  have h₃ : a*priceGraph M W H n t 0 ≤ ∫ z in a..2*a, priceGraph M W H n t z := by
    have e : ∫ _ in a..2*a, priceGraph M W H n t 0 = a*priceGraph M W H n t 0 := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      ring
    rw [← e]
    apply intervalIntegral.integral_mono_on h2a intervalIntegrable_const
      (hc.intervalIntegrable_of_Icc h2a)
    intro z hz
    have hz₀ := ha.le.trans hz.1
    have g₁ := p.tangent hz₀ le_rfl
    have g₂ := mul_nonneg (p.low 0 le_rfl) (show 0 ≤ z-0 by rwa [sub_zero])
    linarith only [g₁,g₂]
  rw [clock_zero] at h₃
  have h₄ : a*W.observedKL M t n ≤ a*(W.potential M t x.val+ε) := by
    change a*W.observedKL M t n ≤ _ at h₃
    have := h₃.trans h₁
    linarith only [this]
  exact le_of_mul_le_mul_left h₄ ha

end Side
end Visibility
