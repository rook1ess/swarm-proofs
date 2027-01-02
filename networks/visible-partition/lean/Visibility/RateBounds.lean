module
public import Visibility.RateSingle

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! The windows at a contact, and one number that controls every error. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] {I : Type u} [Fintype I]

namespace Contact
variable [Nonempty L] {M : SBM L} {R : I → Side L Bool} {d b D T h₁ H₁ C₃ c₁ r : ℝ}
  (c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁) (hd : 0 < d)
  (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

/-- The window of the first price at the contact strength. -/
def winU (γ : ℝ) := windowSize M c.W (simultaneous R) c.small₃ (fun a i => (hw a i).2)
  (moment 1*c.h) (moment 1*γ*c.h/2)

/-- The window of the second price at each strength. -/
def winV (γ y : ℝ) := windowSize M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2)
  (c.h*exp y) (γ*(c.h*exp y))

def gapSize (r : ℝ) := radius (gap (c.nu hw).val c.mu.val) hd b r
def spreadSize (r : ℝ) := ∫ y, radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2 ∂soft
def offError (r : ℝ) := radius (errorMap M c.W c.time.le (c.nu hw).val) hd b r

theorem gap_nonneg' (hb : d ≤ b) (hr : 1 ≤ r) : 0 ≤ c.gapSize hd hw r := radius_nonneg _ hd hb hr
theorem spread_nonneg' : 0 ≤ c.spreadSize hd hw r := integral_nonneg fun _ => sq_nonneg _

def lossCap (M : SBM L) (d b : ℝ) := (2*b)^2+(timeCap d b+Classical.choose (energy_cap M))

omit [DecidableEq L] [Nonempty L] in
theorem energy_le (μ : Law L) : |M.H μ| ≤ Classical.choose (energy_cap M) :=
  (Classical.choose_spec (energy_cap M)).2 μ

omit [DecidableEq L] [Nonempty L] in
theorem lossCap_pos (hd : 0 < d) (hb : 0 < b) : 0 < lossCap M d b := by
  have h₁ := (Classical.choose_spec (energy_cap M)).1
  have h₂ := timeCap_pos hd hb
  unfold lossCap
  positivity

include hd hw in
theorem slip_cap (y : ℝ) : c.slip y ≤ timeCap d b+Classical.choose (energy_cap M) :=
  (abs_sub _ _).trans (add_le_add
    (slope_cap M c.W _ hd hw c.small₄ (c.field_range y).1) (energy_le _))

theorem resid_cap (hb : d ≤ b) (hr : 1 ≤ r) (y : ℝ) : c.resid hd r y ≤ (2*b)^2 :=
  pow_le_pow_left₀ (radius_nonneg _ hd hb hr) (gap_cap hd hb hr _ _) 2

theorem side_cap (hb : d ≤ b) (hr : 1 ≤ r) : c.side hd hw r ≤ 2*lossCap M d b := by
  have h₁ : |clockSlope M c.W (simultaneous R) (c.m+1) c.t (moment 1*c.h)-M.H c.mu.val| ≤
      timeCap d b+Classical.choose (energy_cap M) := (abs_sub _ _).trans (add_le_add
    (slope_cap M c.W _ hd hw c.small₃ c.strength_pos.le) (energy_le _))
  have h₂ : clockDispersion M c.W (simultaneous R) c.small₃ (fun a i => (hw a i).2)
      (moment 1*c.h) hd r ≤ (2*b)^2 :=
    observed_le _ _ _ (Nat.cast_nonneg _) c.strength_pos.le (limited_scatter hd hb hr _)
      fun Q => pow_le_pow_left₀ (radius_nonneg _ hd hb hr) (gap_cap hd hb hr _ _) 2
  have h₃ : radius (clockResidual M c.W (simultaneous R) (c.m+1) c.time.le (moment 1*c.h)) hd b r ^ 2 ≤
      (2*b)^2 := pow_le_pow_left₀ (radius_nonneg _ hd hb hr) (gap_cap hd hb hr _ _) 2
  have h₄ := energy_le (M := M) c.mu.val
  have h₅ := (abs_nonneg _).trans h₄
  have h₆ := (timeCap_pos hd c.small₁.hpos).le
  change |_-M.H c.mu.val|+(_+_) ≤ _
  unfold lossCap
  linarith only [h₁,h₂,h₃,h₅,h₆]

/-- The window controls the loss of the path, up to the frozen part. -/
theorem path_window (hb : d ≤ b) (hr : 1 ≤ r) {C₀ γ : ℝ} (hC : 0 ≤ C₀) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (h : ∀ z s, 0 < s → s ≤ z → z ≤ 1 →
      clockLoss M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2) c.time z hd r ≤
        C₀*windowSize M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2) z s) (y : ℝ) :
    c.resid hd r y+c.slip y ≤ C₀*c.winV hw γ y+lossCap M d b*(c.h*exp y)^3 := by
  have hz : 0 < c.h*exp y := mul_pos c.strength (exp_pos y)
  have hL := lossCap_pos (M := M) hd c.small₁.hpos
  rcases le_total (c.h*exp y) 1 with hy|hy
  · have hh := h _ _ (mul_pos hγ hz) (mul_le_of_le_one_left hz.le hγ') hy
    have he : c.field y = c.h*exp y := min_eq_left hy
    have hq := ReplicaMetric.clock_dispersion_nonneg M c.W (simultaneous R) c.small₄
      (fun a i => (hw a i).2) hz.le hd hb hr
    have hl : c.resid hd r y+c.slip y ≤ clockLoss M c.W (simultaneous R) c.small₄
        (fun a i => (hw a i).2) c.time (c.h*exp y) hd r := by
      unfold resid slip path residualSquare clockLoss
      simp only [he]
      change radius (clockResidual M c.W (simultaneous R) (c.n+1) c.time.le (c.h*exp y)) hd b r ^ 2+
        _ ≤ _
      linarith only [hq]
    apply (hl.trans hh).trans
    apply le_add_of_nonneg_right
    positivity
  · have h₁ := c.slip_cap hd hw y
    have h₂ := c.resid_cap hd (r := r) hb hr y
    have h₃ : 1 ≤ (c.h*exp y)^3 := one_le_pow₀ hy
    have h₄ : 0 ≤ c.winV hw γ y := by
      have hu (a i) := (hw a i).2
      have p := clock_price M c.W (simultaneous R) c.small₄ hu
      have hs : γ*(c.h*exp y) ≤ c.h*exp y := mul_le_of_le_one_left hz.le hγ'
      have hm := p.mono (a := c.h*exp y-γ*(c.h*exp y)) (c := c.h*exp y+γ*(c.h*exp y))
        (by linarith) (by nlinarith)
      have hn : (0:ℝ) < ((c.n+1:ℕ):ℝ) := count_pos _
      change 0 ≤ window (clockGain M c.W (simultaneous R) c.small₄ hu)
        (clockBend M c.W (simultaneous R) c.small₄ hu) ((c.n+1:ℕ):ℝ) _ _
      unfold window
      have hs' := mul_pos hγ hz
      have := sub_nonneg.mpr hm
      positivity
    have h₅ := mul_nonneg hC h₄
    unfold lossCap at hL ⊢
    nlinarith only [h₁,h₂,h₃,h₅,hL]

theorem average_gap (hb : d ≤ b) (hr : 1 ≤ r) (hs : pathRate d b r < 1)
    (hR : Tuned d b (simultaneous R)) (x y : M.Domain) :
    |(simultaneous R).average x.val-(simultaneous R).average y.val| ≤
      readCost d b r*radius (gap x.val y.val) hd b r :=
  tuned_bound (simultaneous R) (kills_gap M x.property y.property) hd hb hr hs hR

theorem spread_int (hb : d ≤ b) (hr : 1 < r) :
    Integrable (fun y => radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2) soft := by
  have hc : Continuous (fun p : fieldSpace M 1 => radius (gap p.1.val (c.nu hw).val) hd b r ^ 2) :=
    ((Side.gap_cont hd hb hr).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_const)).pow 2
  exact ordered_integrable M soft (c.path_rising hw) c.field_mono c.field_range hc

/-- The slopes of the second price are close to one number on average. -/
theorem slope_spread (hb : d ≤ b) (hr : 1 < r) (hs : pathRate d b r < 1)
    (hR : Tuned d b (simultaneous R)) {Y : ℝ} (hY : 0 < Y)
    (hq : readCost d b r ^ 2*c.spreadSize hd hw r+
      (2*markCap (simultaneous R))^2*(c.h^3*moment 3) ≤ Y^2) :
    Spread (fun y => clockGain M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2) (c.h*exp y))
      ((simultaneous R).average (c.nu hw).val) (2*markCap (simultaneous R)) Y := by
  let S := simultaneous R
  have hu (a i) := (hw a i).2
  have p := clock_price M c.W S c.small₄ hu
  have hz (y : ℝ) : 0 ≤ c.h*exp y := mul_nonneg c.strength.le (exp_pos y).le
  have hA (μ : Law L) : S.average μ ∈ Set.Icc 0 (markCap S) :=
    ⟨integral_nonneg fun u => S.cost_nonneg u,average_cap S μ⟩
  have hB (y : ℝ) : |clockGain M c.W S c.small₄ hu (c.h*exp y)-S.average (c.nu hw).val| ≤
      2*markCap S := by
    rw [clock_gain M c.W S c.small₄ hu (hz y)]
    have h₁ := hA (clockLaw M c.W S (c.n+1) c.t (c.h*exp y))
    have h₂ := hA (c.nu hw).val
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  have hc := p.slope_along c.strength.le
  refine ⟨hc,hB,hY,le_trans ?_ hq⟩
  have hi := (c.spread_int hd hw hb hr).const_mul (readCost d b r ^ 2)
  have hj := (cube_int c.h).const_mul ((2*markCap S)^2)
  unfold spreadSize
  rw [← cube_mean,← integral_const_mul,← integral_const_mul,← integral_add hi hj]
  have hl : Integrable (fun y => (clockGain M c.W S c.small₄ hu (c.h*exp y)-
      S.average (c.nu hw).val)^2) soft :=
    Spread.bounded_int ((hc.sub continuous_const).pow 2) (A := (2*markCap S)^2) fun y => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  apply integral_mono hl (hi.add hj)
  intro y
  change (clockGain M c.W S c.small₄ hu (c.h*exp y)-S.average (c.nu hw).val)^2 ≤
    readCost d b r ^ 2*radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2+
      (2*markCap S)^2*(c.h*exp y)^3
  rw [← sq_abs]
  rcases le_total (c.h*exp y) 1 with hy|hy
  · have he : c.field y = c.h*exp y := min_eq_left hy
    have h₁ := average_gap hd hb hr.le hs hR (c.path y) (c.nu hw)
    have h₂ : clockGain M c.W S c.small₄ hu (c.h*exp y) = S.average (c.path y).val := by
      rw [clock_gain M c.W S c.small₄ hu (hz y)]
      change S.average (clockLaw M c.W S (c.n+1) c.t (c.h*exp y)) =
        S.average (clockLaw M c.W S (c.n+1) c.t (c.field y))
      rw [he]
    rw [h₂,← mul_pow]
    apply (pow_le_pow_left₀ (abs_nonneg _) h₁ 2).trans
    apply le_add_of_nonneg_right
    have := hz y
    positivity
  · have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
    have h₂ : 1 ≤ (c.h*exp y)^3 := one_le_pow₀ hy
    have h₃ : (2*markCap S)^2*1 ≤ (2*markCap S)^2*(c.h*exp y)^3 :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    have h₄ : 0 ≤ readCost d b r ^ 2*radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2 := by
      positivity
    change |clockGain M c.W S c.small₄ hu (c.h*exp y)-S.average (c.nu hw).val| ^ 2 ≤ _
    linarith only [h₁,h₃,h₄]

/-- The laws at the contact are nearly stationary without the clock. -/
theorem left_error (hb : d < b) (hr : 1 < r) (hz : moment 1*c.h ≤ 1) :
    radius (errorMap M c.W c.time.le c.mu.val) hd b r ≤
      √(c.side hd hw r)+3*exp 1*b*(moment 1*c.h) := by
  have h₀ := c.strength_pos
  let x := c.mu
  have h₁ := pulse_movement c.W (simultaneous R) hd hb hr (M.updateLaw c.time.le x.property)
    le_rfl h₀.le hz
  rw [sub_zero] at h₁
  have h₂ := triangular hd hb hr x.val (clockBP M c.W (simultaneous R) c.time.le x.property
    (moment 1*c.h)) (clockBP M c.W (simultaneous R) c.time.le x.property 0)
  rw [clock_bp_initial] at h₂
  rw [error_gap M c.W c.time.le x.property]
  have hq := ReplicaMetric.clock_dispersion_nonneg M c.W (simultaneous R) c.small₃
    (fun a i => (hw a i).2) h₀.le hd hb.le hr.le
  have h₃ : radius (gap x.val (clockBP M c.W (simultaneous R) c.time.le x.property
      (moment 1*c.h))) hd b r ≤ √(c.side hd hw r) := by
    apply Real.le_sqrt_of_sq_le
    change radius (clockResidual M c.W (simultaneous R) (c.m+1) c.time.le (moment 1*c.h)) hd b r ^ 2 ≤
      |_|+(_+_)
    have := abs_nonneg (clockSlope M c.W (simultaneous R) (c.m+1) c.t (moment 1*c.h)-
      M.H (clockLaw M c.W (simultaneous R) (c.m+1) c.t (moment 1*c.h)))
    linarith only [this,hq]
  have h₄ : clockBP M c.W (simultaneous R) c.time.le x.property 0 =
      c.W.update M c.time.le x.property := clock_bp_initial M c.W (simultaneous R) c.time.le x.property
  change radius (gap (clockBP M c.W (simultaneous R) c.time.le x.property (moment 1*c.h))
    (clockBP M c.W (simultaneous R) c.time.le x.property 0)) hd b r ≤ _ at h₁
  rw [h₄] at h₁
  linarith only [h₁,h₂,h₃]

/-- Maximality in the strength, in the form used by the scalar argument. -/
theorem touch (hb : d ≤ b) (hr : 1 < r) (hs : pathRate d b r < 1) (hC₃ : 0 ≤ C₃)
    (hR : Tuned d b (simultaneous R)) {Y : ℝ} (hY : 0 < Y)
    (hq : readCost d b r ^ 2*c.spreadSize hd hw r+
      (2*markCap (simultaneous R))^2*(c.h^3*moment 3) ≤ Y^2) :
    Touch (priceGraph M c.W (simultaneous R) (c.m+1) c.t)
      (clockGain M c.W (simultaneous R) c.small₃ (fun a i => (hw a i).2))
      (clockBend M c.W (simultaneous R) c.small₃ (fun a i => (hw a i).2))
      (priceGraph M c.W (simultaneous R) (c.n+1) c.t)
      (clockGain M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2))
      (clockBend M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2))
      (markCap (simultaneous R)) (markCap (simultaneous R)) c.A c.q c.h C₃
      ((simultaneous R).average (c.nu hw).val) (2*markCap (simultaneous R)) Y H₁ :=
  ⟨clock_price _ _ _ _ _,clock_price _ _ _ _ _,c.scale,c.strength,c.room,hC₃,
    c.slope_spread hd hw hb hr hs hR hY hq,c.maximal⟩

end Contact
end Rate
end Visibility
