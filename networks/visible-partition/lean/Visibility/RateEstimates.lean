module
public import Visibility.RateBounds

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! All relations at a contact in terms of one error. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] {I : Type u} [Fintype I]

theorem tailCost_pos : 0 < tailCost := by
  have h₁ := Spread.shift_pos (-2) (by norm_num)
  have h₂ := Spread.shift_pos (-1) (by norm_num)
  have h₃ := moment_pos (-1) (by norm_num)
  have h₄ : 0 < Spread.squareCost := by unfold Spread.squareCost;positivity
  unfold tailCost
  positivity

theorem pointCost_pos : 0 < Touch.pointCost := by
  have h₁ := Touch.gapCost_pos
  have h₂ := moment_pos 1 (by norm_num)
  unfold Touch.pointCost
  positivity

theorem burden_floor {q h y γ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hh : 0 < h) (hγ : 0 < γ)
    (hy : 0 ≤ y) : q^8 ≤ burden q h y γ := by
  have h₁ : 1 ≤ √(1+y/h) := by
    rw [Real.one_le_sqrt]
    have := div_nonneg hy hh.le
    linarith
  have h₂ : q^8 ≤ q^4 := pow_le_pow_of_le_one hq.le hq' (by norm_num)
  have h₃ : q^4*1 ≤ q^4*√(1+y/h) := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₄ : 0 ≤ γ*y^2+q^8/(γ*h)+q^8*y/(γ*h^2) := by positivity
  unfold burden
  linarith

namespace Contact
variable [Nonempty L] {M : SBM L} {R : I → Side L Bool} {d b D T h₁ H₁ C₃ c₁ r : ℝ}

/-- The size of the errors at a contact. -/
def err (c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁) (hd : 0 < d)
  (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (r : ℝ) := √(c.total hd hw r)

/-- Everything that the limit argument needs to know about a contact. -/
structure Estimates (c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁) (hd : 0 < d)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (r K : ℝ) : Prop where
  pos : 0 < c.err hd hw r
  top : c.err hd hw r ≤ K
  amp : c.A*c.q^4 ≤ c.err hd hw r ^ 2
  width : c.h ≤ K*c.err hd hw r
  left : radius (errorMap M c.W c.time.le c.mu.val) hd b r ≤ K*c.err hd hw r
  right : c.offError hd hw r ≤ K*c.err hd hw r
  near : c.spreadSize hd hw r ≤ K*c.err hd hw r ^ 2
  probe : ∀ g, ReplicaMetric.Box d b g →
    readout c.mu.val g-readout (c.nu hw).val g ≤ K*c.err hd hw r ^ 2
  energy : |M.H (c.nu hw).val-M.H c.mu.val| ≤ K*c.err hd hw r ^ 2
  lift : lift c.A c.q c.h ≤ K*(c.err hd hw r+c.gapSize hd hw r)
  tight : ∀ γ, 0 < γ → γ ≤ 1/2 →
    (simultaneous R).average (clockLaw M c.W (simultaneous R) (c.m+1) c.t
        (moment 1*c.h+moment 1*γ*c.h/2))-
      (simultaneous R).average (clockLaw M c.W (simultaneous R) (c.m+1) c.t
        (moment 1*c.h-moment 1*γ*c.h/2)) ≤ K*γ*(c.err hd hw r+c.gapSize hd hw r)
  winU : ∀ γ, 0 < γ → γ ≤ 1/2 →
    c.winU hw γ ≤ K*burden c.q c.h (K*(c.err hd hw r+c.gapSize hd hw r)) γ
  winV : ∀ γ, 0 < γ → γ ≤ 1/2 → Integrable (c.winV hw γ) soft ∧
    ∫ y, c.winV hw γ y ∂soft ≤ K*burden c.q c.h (K*(c.err hd hw r+c.gapSize hd hw r)) γ
  curve : ∀ γ, 0 < γ → γ ≤ 1/2 →
    c.err hd hw r ^ 2 ≤ K*burden c.q c.h (K*(c.err hd hw r+c.gapSize hd hw r)) γ

/-- If the strength, the dispersion and the residual of the mean are controlled by the
errors, and the admissible strengths are small, then all estimates hold. -/
theorem estimates (hd : 0 < d) (hb : d < b) (hb₁ : 1 ≤ b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : pathRate d b r < 1)
    (hR : Tuned d b (simultaneous R)) {C₀ Ks : ℝ} (hC₀ : 0 < C₀) (hK : 0 < Ks) (hc₁ : 0 ≤ c₁)
    (hc : WindowControl.{0} M R hd hw C₀ D T 1 r) :
    ∃ η : ℝ, 0 < η ∧ ∀ h₁ H₁ C₃ : ℝ, h₁ ≤ η → 0 ≤ C₃ → ∃ (K : ℝ) (N₀ : ℕ), 0 < K ∧
      ∀ c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁, N₀ ≤ c.m → N₀ ≤ c.n →
        c.h^2+c.spreadSize hd hw r+c.offError hd hw r ^ 2 ≤ Ks*c.total hd hw r →
          Estimates c hd hw r K := by
  let S := simultaneous R
  let κ := moment 1
  let κ₃ := moment 3
  have hκ : 0 < κ := moment_pos 1 (by norm_num)
  have hκ₃ : 0 < κ₃ := moment_pos 3 (by norm_num)
  have hb₀ : 0 < b := by linarith
  let Lc := lossCap M d b
  have hL : 0 < Lc := lossCap_pos hd hb₀
  let E₀ := tailCap M d b
  have hE₀ : 0 < E₀ := by
    have := timeCap_pos hd hb₀
    unfold E₀ tailCap
    positivity
  let E := 2*Lc*κ₃+E₀
  have hE : 0 < E := by unfold E;positivity
  let η := min 1 (min (1/κ) (1/(2*E*Ks)))
  refine ⟨η,by unfold η;positivity,?_⟩
  intro h₁ H₁ C₃ hη hC₃
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp hc
  let P := readCost d b r
  let m₀ := markCap S
  have hm₀ : 0 ≤ m₀ := norm_nonneg _
  have hP : 0 ≤ P := by
    have h₁ := decay_nonneg hd hb.le r
    have h₂ := row_rate hd hb.le hs
    unfold P readCost tableCost
    have : 0 ≤ (1-decay d b r)⁻¹ := inv_nonneg.mpr (by linarith)
    positivity
  let KY := P^2*Ks+(2*m₀)^2*κ₃*Ks+1
  have hKY : 0 < KY := by unfold KY;positivity
  let Kl := 2*slopeCost*√KY+2*κ*P+6*C₃*√Ks
  have hsc := slopeCost_pos
  have hKl : 0 ≤ Kl := by unfold Kl;positivity
  let Kr := √KY+Kl+C₃*√Ks
  have hKr : 0 ≤ Kr := by unfold Kr;positivity
  have hpc := pointCost_pos
  have htc := tailCost_pos
  let Kc := 4*C₀*(Touch.pointCost+tailCost)+2
  have hKc : 0 < Kc := by unfold Kc;positivity
  let Kt := 7*Lc+1+E₀+1
  let Ke := 3*exp 1*b*κ*√Ks+1
  let Kp := c₁+1+E₀*Ks+1
  have hKe : 0 < Ke := by unfold Ke;positivity
  have hKp : 0 < Kp := by unfold Kp;positivity
  have hKt : 0 < Kt := by unfold Kt;positivity
  have hgc := Touch.gapCost_pos
  let Kg := Touch.gapCost*Kr
  have hKg : 0 ≤ Kg := by unfold Kg;positivity
  let K := Kt+√Ks+Ke+Ks+Kp+Kr+Touch.pointCost+tailCost+Kc+Kg
  have hKpos : 0 < K := by unfold K;positivity
  refine ⟨K,N₀,hKpos,?_⟩
  intro c hm hn hq
  let Q := c.total hd hw r
  have hQ : 0 < Q := c.total_pos hd hw hb.le hr.le
  let X := c.err hd hw r
  have hX : 0 < X := Real.sqrt_pos.mpr hQ
  have hXQ : X^2 = Q := Real.sq_sqrt hQ.le
  let ρ := c.gapSize hd hw r
  have hρ : 0 ≤ ρ := c.gap_nonneg' hd hw hb.le hr.le
  have hh := c.strength
  have hη' := c.width.trans hη
  have hh1 : c.h ≤ 1 := hη'.trans (min_le_left _ _)
  have hhκ : κ*c.h ≤ 1 := by
    have h := hη'.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hκ] at h
    linarith
  have hhE : c.h*(2*E*Ks) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hη'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsp := c.spread_nonneg' hd hw (r := r)
  have hof := sq_nonneg (c.offError hd hw r)
  have hh2 : c.h^2 ≤ Ks*Q := by linarith only [hq,hsp,hof]
  have hh3 : c.h^3 ≤ Ks*Q := by
    have : c.h^3 ≤ c.h^2 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
    linarith
  have hhX : c.h ≤ √Ks*X := by
    unfold X err
    rw [← Real.sqrt_mul hK.le]
    exact Real.le_sqrt_of_sq_le hh2
  have habs : E*c.h^3 ≤ Q/2 := by
    have h₂ : E*c.h^3 = E*c.h*c.h^2 := by ring
    rw [h₂]
    have h₃ : E*c.h*c.h^2 ≤ E*c.h*(Ks*Q) := mul_le_mul_of_nonneg_left hh2 (by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hhE hQ.le
    nlinarith only [h₃,h₄]
  obtain ⟨e₁,e₂,e₃⟩ := c.energy_line hd hw hb₁ hb.le hr.le
  obtain ⟨p₁,p₂,p₃,p₄⟩ := c.total_parts hd hw hb.le hr.le
  have hbn := c.bulge_nonneg hw
  have hrn := c.resid_nonneg hd (r := r)
  have hsn := c.side_nonneg hd hw hb.le hr.le
  have hln := c.slip_nonneg
  have hpn := c.pen_nonneg
  have hq4 : c.q^4 ≤ c.A*c.q^4 := le_mul_of_one_le_left (by have := c.scale;positivity) c.amp
  have hq8 : c.q^8 ≤ c.q^4 := pow_le_pow_of_le_one c.scale.le c.one (by norm_num)
  have hq8Q : c.q^8 ≤ Q := by linarith
  let Y := √KY*X
  have hY : 0 < Y := by unfold Y;positivity
  have hYQ : Y^2 = KY*Q := by unfold Y;rw [mul_pow,Real.sq_sqrt hKY.le,hXQ]
  have hYq : P^2*c.spreadSize hd hw r+(2*m₀)^2*(c.h^3*κ₃) ≤ Y^2 := by
    have h₂ : P^2*c.spreadSize hd hw r ≤ P^2*(Ks*Q) :=
      mul_le_mul_of_nonneg_left (by linarith only [hq,hof,sq_nonneg c.h]) (sq_nonneg _)
    have h₃ : (2*m₀)^2*(c.h^3*κ₃) ≤ (2*m₀)^2*(Ks*Q*κ₃) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh3 hκ₃.le) (sq_nonneg _)
    rw [hYQ]
    unfold KY
    nlinarith only [h₂,h₃,hQ]
  have k := c.touch hd hw hb.le hr hs hC₃ hR hY hYq
  have hlift : lift c.A c.q c.h ≤ Kl*(X+ρ) := by
    have h₂ := k.lift_bound
    have h₃ : clockGain M c.W S c.small₃ (fun a i => (hw a i).2) (κ*c.h) = S.average c.mu.val :=
      clock_gain M c.W S c.small₃ (fun a i => (hw a i).2) c.strength_pos.le
    change _ ≤ _+2*κ*(S.average (c.nu hw).val-clockGain M c.W S c.small₃
      (fun a i => (hw a i).2) (κ*c.h))+_ at h₂
    rw [h₃] at h₂
    have h₄ := (le_abs_self _).trans (average_gap hd hb.le hr.le hs hR (c.nu hw) c.mu)
    have h₅ : 2*κ*(S.average (c.nu hw).val-S.average c.mu.val) ≤ 2*κ*(P*ρ) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    have h₆ : 6*C₃*c.h ≤ 6*C₃*(√Ks*X) := mul_le_mul_of_nonneg_left hhX (by positivity)
    have h₇ : 0 ≤ 2*slopeCost*√KY*ρ := by positivity
    have h₈ : 0 ≤ 2*κ*P*X := by positivity
    have h₉ : 0 ≤ 6*C₃*√Ks*ρ := by positivity
    have e : Kl*(X+ρ) = 2*slopeCost*(√KY*X)+2*κ*(P*ρ)+6*C₃*(√Ks*X)+
        (2*slopeCost*√KY*ρ+2*κ*P*X+6*C₃*√Ks*ρ) := by unfold Kl;ring
    rw [e]
    linarith only [h₂,h₅,h₆,h₇,h₈,h₉]
  have hl₀ := lift_nonneg (A := c.A) c.scale hh.le
  have hreach : reach c.A c.q C₃ c.h Y ≤ Kr*(X+ρ) := by
    have h₂ : C₃*c.h ≤ C₃*(√Ks*X) := mul_le_mul_of_nonneg_left hhX hC₃
    have h₃ : 0 ≤ √KY*ρ := by positivity
    have h₄ : 0 ≤ C₃*√Ks*ρ := by positivity
    have e : Kr*(X+ρ) = √KY*X+Kl*(X+ρ)+C₃*(√Ks*X)+(√KY*ρ+C₃*√Ks*ρ) := by unfold Kr;ring
    unfold reach
    rw [e]
    unfold Y
    linarith only [hlift,h₂,h₃,h₄]
  have hYr : Y ≤ reach c.A c.q C₃ c.h Y := by
    unfold reach
    have := mul_nonneg hC₃ hh.le
    linarith
  have hKK {a : ℝ} (ha : 0 ≤ a) {K' : ℝ} (h : K' ≤ K) : K'*a ≤ K*a :=
    mul_le_mul_of_nonneg_right h ha
  have hKs := Real.sqrt_nonneg Ks
  have hKrK : Kr ≤ K := by unfold K;linarith
  have hreachK : reach c.A c.q C₃ c.h Y ≤ K*(X+ρ) :=
    hreach.trans (hKK (by positivity) hKrK)
  let B := fun γ => burden c.q c.h (K*(X+ρ)) γ
  have hB {γ : ℝ} (hγ : 0 < γ) : 0 ≤ B γ :=
    burden_nonneg c.scale hh hγ (by positivity)
  have hu' {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/2) : c.winU hw γ ≤ Touch.pointCost*B γ := by
    have h₂ := k.point_window (count_pos (c.m+1)) c.count₁ hγ hγ'
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hpc.le)
    exact burden_mono c.scale hh hγ (reach_pos c.scale hh.le hC₃ hY).le hreachK
  have hv' {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/2) : Integrable (c.winV hw γ) soft ∧
      ∫ y, c.winV hw γ y ∂soft ≤ tailCost*B γ := by
    have h₂ := average_window k.right hh k.spread c.scale (count_pos (c.n+1)) c.count₂ hγ hγ'
    refine ⟨h₂.1,h₂.2.trans (mul_le_mul_of_nonneg_left ?_ htc.le)⟩
    exact burden_mono c.scale hh hγ hY.le (hYr.trans hreachK)
  have hcurve {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/2) : Q ≤ Kc*B γ := by
    have hγ1 : γ ≤ 1 := by linarith
    have hz := c.strength_pos
    have h₂ : c.side hd hw r ≤ C₀*c.winU hw γ := by
      refine hN (c.m+1) (by omega) c.t c.time c.top c.small₃ c.W c.mom _ _ ?_ ?_ hhκ
      · positivity
      · have : moment 1*γ*c.h/2 = moment 1*c.h*(γ/2) := by ring
        rw [this]
        exact mul_le_of_le_one_right hz.le (by linarith)
    have h₃ := c.path_window hd hw hb.le hr.le hC₀.le hγ hγ1
      (fun z s h₄ h₅ h₆ => hN (c.n+1) (by omega) c.t c.time c.top c.small₄ c.W c.mom z s h₄ h₅ h₆)
    have h₄ : (∫ y, c.resid hd r y ∂soft)+(∫ y, c.slip y ∂soft) ≤
        C₀*(∫ y, c.winV hw γ y ∂soft)+Lc*(c.h^3*κ₃) := by
      rw [← integral_add (c.resid_int hd hw hb hr) (c.slip_int hd hw),← cube_mean,
        ← integral_const_mul,← integral_const_mul,
        ← integral_add ((hv' hγ hγ').1.const_mul _) ((cube_int c.h).const_mul _)]
      exact integral_mono ((c.resid_int hd hw hb hr).add (c.slip_int hd hw))
        (((hv' hγ hγ').1.const_mul _).add ((cube_int c.h).const_mul _)) h₃
    have h₅ := mul_le_mul_of_nonneg_left (hu' hγ hγ') hC₀.le
    have h₆ := mul_le_mul_of_nonneg_left (hv' hγ hγ').2 hC₀.le
    have h₇ : c.q^8 ≤ B γ := burden_floor c.scale c.one hh hγ (by positivity)
    have e : Q = c.A*c.q^4+c.pen+c.bulge hw+(∫ y, c.resid hd r y ∂soft)+
      (∫ y, c.slip y ∂soft)+c.side hd hw r := rfl
    have e' : E*c.h^3 = 2*(Lc*(c.h^3*κ₃))+E₀*c.h^3 := by unfold E;ring
    have e'' : Kc*B γ = 4*(C₀*(Touch.pointCost*B γ))+4*(C₀*(tailCost*B γ))+2*B γ := by
      unfold Kc;ring
    rw [e'']
    rw [e'] at habs
    change _ ≤ _+_+c.q^8+E₀*c.h^3 at e₁
    linarith only [e,e₁,h₂,h₄,h₅,h₆,h₇,habs,hrn]
  have hQn := hQ.le
  refine ⟨hX,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h₂ : X ≤ Q+1 := by
      unfold X err
      rw [Real.sqrt_le_left (by positivity)]
      change Q ≤ _
      nlinarith only [hQ]
    have h₃ : Q ≤ 7*Lc+1+E₀ := by
      have h₄ := c.side_cap hd hw hb.le hr.le
      have h₅ : (∫ y, c.slip y ∂soft) ≤ Lc := by
        have hh := integral_mono (c.slip_int hd hw) (integrable_const Lc) fun y => by
          have := c.slip_cap hd hw y
          change c.slip y ≤ lossCap M d b
          unfold lossCap
          linarith [sq_nonneg (2*b)]
        rwa [integral_const,probReal_univ,one_smul] at hh
      have h₆ : (∫ y, c.resid hd r y ∂soft) ≤ Lc := by
        have hh := integral_mono (c.resid_int hd hw hb hr) (integrable_const Lc) fun y => by
          have h₇ := c.resid_cap hd (r := r) hb.le hr.le y
          have h₈ := timeCap_pos hd hb₀
          have h₉ := (Classical.choose_spec (energy_cap M)).1
          change c.resid hd r y ≤ lossCap M d b
          unfold lossCap
          linarith
        rwa [integral_const,probReal_univ,one_smul] at hh
      have h₇ : c.q^8 ≤ 1 := pow_le_one₀ c.scale.le c.one
      have h₈ : E₀*c.h^3 ≤ E₀*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh.le hh1) hE₀.le
      have e : Q = c.A*c.q^4+c.pen+c.bulge hw+(∫ y, c.resid hd r y ∂soft)+
        (∫ y, c.slip y ∂soft)+c.side hd hw r := rfl
      change _ ≤ _+_+c.q^8+E₀*c.h^3 at e₁
      change c.side hd hw r ≤ 2*Lc at h₄
      linarith only [e,e₁,h₄,h₅,h₆,h₇,h₈]
    change X ≤ K
    unfold K Kt
    linarith
  · exact p₁.trans hXQ.ge
  · exact hhX.trans (hKK hX.le (by unfold K;linarith))
  · have h₂ := c.left_error hd hw hb hr hhκ
    have h₃ : √(c.side hd hw r) ≤ X := Real.sqrt_le_sqrt (by linarith only [p₄,hln])
    have h₄ : 3*exp 1*b*(κ*c.h) ≤ 3*exp 1*b*(κ*(√Ks*X)) := by gcongr
    have h₅ : Ke*X = X+3*exp 1*b*(κ*(√Ks*X)) := by unfold Ke;ring
    exact (h₂.trans ((add_le_add h₃ h₄).trans_eq h₅.symm)).trans
      (hKK hX.le (by unfold K;linarith))
  · have h₂ : c.offError hd hw r ≤ √Ks*X := by
      unfold X err
      rw [← Real.sqrt_mul hK.le]
      exact Real.le_sqrt_of_sq_le (by linarith only [hq,hsp,sq_nonneg c.h])
    exact h₂.trans (hKK hX.le (by unfold K;linarith))
  · change _ ≤ K*X^2
    rw [hXQ]
    exact (by linarith only [hq,hof,sq_nonneg c.h] : c.spreadSize hd hw r ≤ Ks*Q).trans
      (hKK hQn (by unfold K;linarith))
  · intro g hg
    have h₂ := c.probe_line hd hw hb₁ hg
    have h₃ : 2*(2*b+1)^2*(c.h^3*κ₃) ≤ E₀*c.h^3 := by
      have h₄ := timeCap_pos hd hb₀
      have h₅ : 0 ≤ timeCap d b*(c.h^3*κ₃) := by positivity
      have e : E₀*c.h^3 = 2*(timeCap d b*(c.h^3*κ₃))+2*(2*b+1)^2*(c.h^3*κ₃) := by
        unfold E₀ tailCap;ring
      rw [e]
      linarith
    have h₄ : E₀*c.h^3 ≤ E₀*(Ks*Q) := mul_le_mul_of_nonneg_left hh3 hE₀.le
    have h₅ : c₁*c.pen ≤ c₁*Q := mul_le_mul_of_nonneg_left p₂ hc₁
    change _ ≤ K*X^2
    rw [hXQ]
    refine le_trans ?_ (hKK hQn (by unfold K;linarith : Kp ≤ K))
    unfold Kp
    nlinarith only [h₂,h₃,h₄,h₅,hq8Q,hQ]
  · have h₄ : E₀*c.h^3 ≤ E₀*(Ks*Q) := mul_le_mul_of_nonneg_left hh3 hE₀.le
    have h₅ : c₁*c.pen ≤ c₁*Q := mul_le_mul_of_nonneg_left p₂ hc₁
    have h₆ : 0 ≤ c₁*Q := mul_nonneg hc₁ hQn
    change |_| ≤ K*X^2
    rw [hXQ]
    refine le_trans ?_ (hKK hQn (by unfold K;linarith : Kp ≤ K))
    change _ ≤ _+_+E₀*c.h^3 at e₂
    change _ ≤ _+_+E₀*c.h^3 at e₃
    unfold Kp
    rw [abs_le]
    constructor <;> nlinarith only [e₂,e₃,h₄,h₅,h₆,hq8Q,p₄,hQ]
  · exact hlift.trans (hKK (by positivity) (by
      have h₂ := Real.sqrt_nonneg KY
      have h₃ : 0 ≤ C₃*√Ks := by positivity
      unfold K Kr
      linarith))
  · intro γ hγ hγ'
    have h₂ := k.gap_bound hγ hγ'
    have hz₁ : 0 ≤ moment 1*c.h+moment 1*γ*c.h/2 := by positivity
    have hz₂ : 0 ≤ moment 1*c.h-moment 1*γ*c.h/2 := by
      have e : moment 1*c.h-moment 1*γ*c.h/2 = moment 1*c.h*(1-γ/2) := by ring
      rw [e]
      exact mul_nonneg c.strength_pos.le (by linarith)
    rw [clock_gain M c.W S c.small₃ (fun a i => (hw a i).2) hz₁,
      clock_gain M c.W S c.small₃ (fun a i => (hw a i).2) hz₂] at h₂
    have h₃ : Touch.gapCost*γ*reach c.A c.q C₃ c.h Y ≤ Touch.gapCost*γ*(Kr*(X+ρ)) :=
      mul_le_mul_of_nonneg_left hreach (by positivity)
    have h₄ : Kg*(γ*(X+ρ)) ≤ K*(γ*(X+ρ)) := hKK (by positivity) (by unfold K;linarith)
    have e : Touch.gapCost*γ*(Kr*(X+ρ)) = Kg*(γ*(X+ρ)) := by unfold Kg;ring
    have e' : K*γ*(X+ρ) = K*(γ*(X+ρ)) := by ring
    change _ ≤ K*γ*(X+ρ)
    rw [e']
    rw [e] at h₃
    exact h₂.trans (h₃.trans h₄)
  · intro γ hγ hγ'
    exact (hu' hγ hγ').trans (hKK (hB hγ) (by unfold K;linarith))
  · intro γ hγ hγ'
    exact ⟨(hv' hγ hγ').1,(hv' hγ hγ').2.trans (hKK (hB hγ) (by unfold K;linarith))⟩
  · intro γ hγ hγ'
    change X^2 ≤ _
    rw [hXQ]
    exact (hcurve hγ hγ').trans (hKK (hB hγ) (by unfold K;linarith))

end Contact
end Rate
end Visibility
