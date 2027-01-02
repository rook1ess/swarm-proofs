module
public import Visibility.RateTuned
public import Visibility.RateMark
public import Visibility.RateContact
public import Visibility.SmoothingTheorem

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
One contact of two finite networks. The first price is read at one strength, the
second is averaged over the strengths. Beyond strength one the path of laws is
frozen; the error is of third order in the strength.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] {Z : Type u} [Fintype Z]

section tails
variable {h B : ℝ} {G : ℝ → ℝ}

theorem cube_int (h : ℝ) : Integrable (fun y => (h*exp y)^3) soft := by
  have hh := (exp_soft (k := 3) (by norm_num)).const_mul (h^3)
  refine hh.congr (Eventually.of_forall fun y => ?_)
  change h^3*exp (3*y) = (h*exp y)^3
  rw [mul_pow,← exp_nat_mul]
  norm_num

theorem cube_mean (h : ℝ) : ∫ y, (h*exp y)^3 ∂soft = h^3*moment 3 := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (h*exp y)^3 = h^3*exp (3*y)
  rw [mul_pow,← exp_nat_mul]
  norm_num

/-- Freezing a bounded observable beyond strength one. -/
theorem tail_compare (hh : 0 ≤ h) (hB : 0 ≤ B) (hG : ∀ z, 0 ≤ z → |G z| ≤ B)
    (h₁ : Integrable (fun y => G (h*exp y)) soft)
    (h₂ : Integrable (fun y => G (min (h*exp y) 1)) soft) :
    |(∫ y, G (h*exp y) ∂soft)-∫ y, G (min (h*exp y) 1) ∂soft| ≤ 2*B*(h^3*moment 3) := by
  rw [← integral_sub h₁ h₂,← cube_mean,← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono (h₁.sub h₂).abs ((cube_int h).const_mul _)
  intro y
  have hz : 0 ≤ h*exp y := mul_nonneg hh (exp_pos y).le
  change |G (h*exp y)-G (min (h*exp y) 1)| ≤ 2*B*(h*exp y)^3
  rcases le_total (h*exp y) 1 with hy|hy
  · rw [min_eq_left hy,sub_self,abs_zero]
    positivity
  · have hc : 1 ≤ (h*exp y)^3 := one_le_pow₀ hy
    have hd := (abs_sub _ _).trans (add_le_add (hG _ hz)
      (hG (min (h*exp y) 1) (le_min hz zero_le_one)))
    nlinarith

end tails

section laws
variable (M : SBM L) {J : Type*} [Fintype J] (W : Side L J) (H : Side L Z)
  {n : ℕ} [NeZero n] {b t : ℝ}

theorem law_along (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hp : ∀ y, 0 ≤ φ y) (f : C(Msg L,ℝ)) :
    Continuous fun y => Star.eval f (clockLaw M W H n t (φ y)) := by
  simp only [fun y => clock_eval M W H sm hu (hp y) f]
  have hc : Continuous (observed (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
      (fun Q => Star.eval f (emp Q))) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (observed_deriv (M.iid n) (baseData M W sm hu) (MarkFlow.site H n) n
      (norm_nonneg f) (fun Q => eval_absolute f (emp Q)) z).continuousAt
  exact hc.comp hφ

omit [DecidableEq L] in
theorem readout_range {d : ℝ} (hd : 0 < d) (hb : 1 ≤ b) {g : L → ℝ}
    (hg : ReplicaMetric.Box d b g) (μ : Law L) : readout μ g ∈ Set.Icc 0 ((2*b+1)^2) := by
  have hc : Continuous fun u : Msg L => Λ (linearTest g u) := (lam g).continuous
  have hr (u : Msg L) : Λ (linearTest g u) ∈ Set.Icc 0 ((2*b+1)^2) := by
    have hx := linear_range hg u
    exact ⟨Λ_nonneg (hd.trans_le hx.1),(le_abs_self _).trans
      (lambda_range hd hb ⟨by linarith [hx.1],by linarith [hx.2]⟩)⟩
  refine ⟨integral_nonneg fun u => (hr u).1,?_⟩
  have hh := integral_mono (μ := μ.toMeasure) (compact_int hc)
    (integrable_const ((2*b+1)^2)) fun u => (hr u).2
  rw [integral_const,probReal_univ,one_smul] at hh
  exact hh

omit [DecidableEq L] in
theorem energy_cap : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ : Law L, |M.H μ| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_univ (X := Law L)).exists_bound_of_continuousOn M.H_cont.continuousOn
  exact ⟨max B 0,le_max_right _ _,fun μ => (hB μ (Set.mem_univ _)).trans (le_max_left _ _)⟩

omit [DecidableEq L] in
/-- Control of all probes in one direction controls the energy in that direction. -/
theorem energy_probe {d e : ℝ} (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) {μ ν : Law L}
    (h : ∀ g, ReplicaMetric.Box d b g → readout μ g-readout ν g ≤ e) :
    M.H μ-M.H ν ≤ e := by
  have hp (w : Msg L) : M.probe μ w-M.probe ν w ≤ e := by
    have hb : ReplicaMetric.Box d b (columnMean M w) := fun j =>
      range_mean (g := M.kernel j) (hw j) w
    have hh := h _ hb
    rwa [row_readout,row_readout] at hh
  have hi (ξ ρ : Law L) : Integrable (fun w => M.probe ξ w) ρ.toMeasure :=
    compact_int (M.probe_cont ξ)
  have hk (ρ : Law L) : M.coupling ρ μ-M.coupling ρ ν ≤ e := by
    unfold SBM.coupling
    rw [← integral_sub (hi μ ρ) (hi ν ρ)]
    have hh := integral_mono (μ := ρ.toMeasure) ((hi μ ρ).sub (hi ν ρ)) (integrable_const e) hp
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh
  have h₁ := hk μ
  have h₂ := hk ν
  rw [M.H_coupling,M.H_coupling]
  rw [M.coupling_comm ν μ] at h₂
  linarith

omit [DecidableEq L] in
theorem jensen_pos {x : ℝ → M.Domain} (hx : rising M x) :
    0 ≤ jensenGap M (rising_weak M soft hx) := by
  let p := rising_weak M soft hx
  have hi := rising_energy M soft hx
  have h := interaction_mean M p hi
  have hn : 0 ≤ ∫ i, meanInteraction M p (x i).val ∂soft := by
    apply integral_nonneg
    intro i
    change 0 ≤ meanInteraction M p (x i).val
    rw [← gap_mean M p hi]
    apply integral_nonneg
    intro j
    rcases le_total j i with hj|hj
    · exact quadratic_gap_nonneg M (s := 0) (z := 0) (Or.inl ⟨le_rfl,hx j i hj⟩)
    · exact quadratic_gap_nonneg M (s := 0) (z := 0) (Or.inr ⟨le_rfl,hx i j hj⟩)
  rw [h] at hn
  linarith

end laws

/-- A point where the penalized difference of two prices is almost maximal. -/
structure Contact (M : SBM L) (H : Side L Z) (d b D T h₁ H₁ C₃ c₁ : ℝ) where
  J : Type
  [fin : Fintype J]
  W : Side L J
  m : ℕ
  n : ℕ
  [posm : NeZero m]
  [posn : NeZero n]
  A : ℝ
  q : ℝ
  t : ℝ
  h : ℝ
  pen : ℝ
  mom : MomentBound W D
  time : 0 < t
  top : t ≤ T
  small₁ : Small (t/m) b
  small₂ : Small (t/n) b
  amp : 1 ≤ A
  scale : 0 < q
  one : q ≤ 1
  count₁ : 1/((m+1:ℕ):ℝ) ≤ q^8
  count₂ : 1/((n+1:ℕ):ℝ) ≤ q^8
  strength : 0 < h
  width : h ≤ h₁
  room : 2*h ≤ H₁
  pen_nonneg : 0 ≤ pen
  rate : 0 ≤ c₁
  maximal : ∀ h', 0 ≤ h' → h' ≤ H₁ →
    profile (priceGraph M W H (m+1) t) (priceGraph M W H (n+1) t) (reward A q) C₃ h' ≤
      profile (priceGraph M W H (m+1) t) (priceGraph M W H (n+1) t) (reward A q) C₃ h
  slope : clockSlope M W H (m+1) t (moment 1*h)-∫ y, clockSlope M W H (n+1) t (h*exp y) ∂soft =
    A*q^4+(c₁+1)*pen
  probe : ∀ g, ReplicaMetric.Box d b g → readout (clockLaw M W H (m+1) t (moment 1*h)) g-
    ∫ y, readout (clockLaw M W H (n+1) t (h*exp y)) g ∂soft ≤ c₁*pen+q^8

attribute [instance] Contact.fin Contact.posm Contact.posn

namespace Contact
variable {M : SBM L} {H : Side L Z} {d b D T h₁ H₁ C₃ c₁ r : ℝ}
  (c : Contact M H d b D T h₁ H₁ C₃ c₁) (hd : 0 < d)
  (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

def field (y : ℝ) := min (c.h*exp y) 1

theorem field_range (y : ℝ) : c.field y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (mul_nonneg c.strength.le (exp_pos y).le) zero_le_one,min_le_right _ _⟩

theorem field_mono : Monotone c.field := fun _ _ h =>
  min_le_min_right _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) c.strength.le)

theorem field_cont : Continuous c.field :=
  (continuous_const.mul continuous_exp).min continuous_const

theorem small₃ : Small (c.t/((c.m+1:ℕ):ℝ)) b := nextSmall c.small₁ c.time
theorem small₄ : Small (c.t/((c.n+1:ℕ):ℝ)) b := nextSmall c.small₂ c.time

def mu : M.Domain :=
  ⟨clockLaw M c.W H (c.m+1) c.t (moment 1*c.h),clock_prior M c.W H _ _ _⟩

def path (y : ℝ) : M.Domain :=
  ⟨clockLaw M c.W H (c.n+1) c.t (c.field y),clock_prior M c.W H _ _ _⟩

include hw in
theorem path_rising : rising M c.path := fun i _ h =>
  clock_mono M c.W H c.small₄ (fun a i => (hw a i).2) (c.field_range i).1 (c.field_mono h)

def nu : M.Domain := posteriorMean M (rising_weak M soft (c.path_rising hw))

def resid (r : ℝ) (y : ℝ) := residualSquare M c.W H c.time.le hd b r c.path c.field y
def slip (y : ℝ) := |clockSlope M c.W H (c.n+1) c.t (c.field y)-M.H (c.path y).val|
def side (r : ℝ) :=
  clockLoss M c.W H c.small₃ (fun a i => (hw a i).2) c.time (moment 1*c.h) hd r
def bulge := jensenGap M (rising_weak M soft (c.path_rising hw))

/-- All errors at the contact, and all quantities controlled by them. -/
def total (r : ℝ) := c.A*c.q^4+c.pen+c.bulge hw+(∫ y, c.resid hd r y ∂soft)+
  (∫ y, c.slip y ∂soft)+c.side hd hw r

def tailCap (_M : SBM L) (d b : ℝ) := 2*(timeCap d b+(2*b+1)^2)*moment 3

theorem strength_pos : 0 < moment 1*c.h :=
  mul_pos (moment_pos 1 (by norm_num)) c.strength

theorem nu_readout (g : L → ℝ) :
    readout (c.nu hw).val g = ∫ y, readout (c.path y).val g ∂soft :=
  (rising_weak M soft (c.path_rising hw)).eval (lam g)

theorem nu_average : H.average (c.nu hw).val = ∫ y, H.average (c.path y).val ∂soft :=
  (rising_weak M soft (c.path_rising hw)).charge H

include hd hw in
theorem slip_int : Integrable c.slip soft := by
  have h₁ : Integrable (fun y => clockSlope M c.W H (c.n+1) c.t (c.field y)) soft :=
    Spread.bounded_int ((slope_cont M c.W H c.small₄ hw hd).comp c.field_cont)
      (fun y => slope_cap M c.W H hd hw c.small₄ (c.field_range y).1)
  exact (h₁.sub (rising_energy M soft (c.path_rising hw))).abs

include hw in
theorem resid_int (hb : d < b) (hr : 1 < r) : Integrable (c.resid hd r) soft :=
  rising_residual M c.W H hd hb hr hw soft c.time.le (c.path_rising hw) c.field_mono c.field_range

theorem slip_nonneg : 0 ≤ ∫ y, c.slip y ∂soft := integral_nonneg fun _ => abs_nonneg _
theorem resid_nonneg : 0 ≤ ∫ y, c.resid hd r y ∂soft := integral_nonneg fun _ => sq_nonneg _
theorem bulge_nonneg : 0 ≤ c.bulge hw :=
  jensen_pos M (c.path_rising hw)

theorem side_nonneg (hb : d ≤ b) (hr : 1 ≤ r) [Nonempty L] : 0 ≤ c.side hd hw r :=
  ReplicaMetric.loss_nonneg M c.W H _ _ c.time c.strength_pos.le hd hb hr

theorem total_pos (hb : d ≤ b) (hr : 1 ≤ r) [Nonempty L] : 0 < c.total hd hw r := by
  have h₁ := c.slip_nonneg
  have h₂ := c.resid_nonneg hd (r := r)
  have h₃ := c.bulge_nonneg hw
  have h₄ := c.side_nonneg hd hw hb hr
  have h₅ := mul_pos (zero_lt_one.trans_le c.amp) (pow_pos c.scale 4)
  have h₆ := c.pen_nonneg
  unfold total
  linarith

theorem total_parts (hb : d ≤ b) (hr : 1 ≤ r) [Nonempty L] :
    c.A*c.q^4 ≤ c.total hd hw r ∧ c.pen ≤ c.total hd hw r ∧
    c.bulge hw+(∫ y, c.resid hd r y ∂soft) ≤ c.total hd hw r ∧
    c.side hd hw r+(∫ y, c.slip y ∂soft) ≤ c.total hd hw r := by
  have h₁ := c.slip_nonneg
  have h₂ := c.resid_nonneg hd (r := r)
  have h₃ := c.bulge_nonneg hw
  have h₄ := c.side_nonneg hd hw hb hr
  have h₅ := mul_pos (zero_lt_one.trans_le c.amp) (pow_pos c.scale 4)
  have h₆ := c.pen_nonneg
  unfold total
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

include hw hd in
theorem probe_line (hb : 1 ≤ b) {g : L → ℝ} (hg : ReplicaMetric.Box d b g) :
    readout c.mu.val g-readout (c.nu hw).val g ≤
      c₁*c.pen+c.q^8+2*(2*b+1)^2*(c.h^3*moment 3) := by
  have hu (a i) := (hw a i).2
  have hc {φ : ℝ → ℝ} (hφ : Continuous φ) (hp : ∀ y, 0 ≤ φ y) :
      Integrable (fun y => readout (clockLaw M c.W H (c.n+1) c.t (φ y)) g) soft :=
    Spread.bounded_int (law_along M c.W H c.small₄ hu hφ hp (lam g)) (A := (2*b+1)^2) fun y => by
      have hr := readout_range hd hb hg (clockLaw M c.W H (c.n+1) c.t (φ y))
      change |readout _ g| ≤ _
      rw [abs_of_nonneg hr.1]
      exact hr.2
  have ht := tail_compare (G := fun z => readout (clockLaw M c.W H (c.n+1) c.t z) g)
    c.strength.le (sq_nonneg (2*b+1)) (fun z _ => by
      have hr := readout_range hd hb hg (clockLaw M c.W H (c.n+1) c.t z)
      rw [abs_of_nonneg hr.1]
      exact hr.2)
    (hc (continuous_const.mul continuous_exp) fun y => mul_nonneg c.strength.le (exp_pos y).le)
    (hc c.field_cont fun y => (c.field_range y).1)
  have h := c.probe g hg
  rw [c.nu_readout hw]
  change readout (clockLaw M c.W H (c.m+1) c.t (moment 1*c.h)) g-
    ∫ y, readout (clockLaw M c.W H (c.n+1) c.t (min (c.h*exp y) 1)) g ∂soft ≤ _
  linarith only [h,(abs_le.mp ht).2]

include hd in
/-- The first-order conditions in the density and in the marks. -/
theorem energy_line (hb : 1 ≤ b) (hdb : d ≤ b) (hr : 1 ≤ r) :
    c.A*c.q^4+c.pen+c.bulge hw ≤
      c.side hd hw r+(∫ y, c.slip y ∂soft)+c.q^8+tailCap M d b*c.h^3 ∧
    M.H c.mu.val-M.H (c.nu hw).val ≤ c₁*c.pen+c.q^8+tailCap M d b*c.h^3 ∧
    M.H (c.nu hw).val-M.H c.mu.val ≤
      c.side hd hw r+(∫ y, c.slip y ∂soft)+tailCap M d b*c.h^3 := by
  have hu (a i) := (hw a i).2
  have hb₀ : 0 < b := by linarith
  have hC := timeCap_pos hd hb₀
  have hh := c.strength
  have hκ := moment_pos 3 (by norm_num)
  have hh₃ : 0 ≤ c.h^3*moment 3 := by positivity
  have hS {φ : ℝ → ℝ} (hφ : Continuous φ) (hp : ∀ y, 0 ≤ φ y) :
      Integrable (fun y => clockSlope M c.W H (c.n+1) c.t (φ y)) soft :=
    Spread.bounded_int ((slope_cont M c.W H c.small₄ hw hd).comp hφ)
      (fun y => slope_cap M c.W H hd hw c.small₄ (hp y))
  have ht := tail_compare (G := clockSlope M c.W H (c.n+1) c.t) hh.le hC.le
    (fun z hz => slope_cap M c.W H hd hw c.small₄ hz)
    (hS (continuous_const.mul continuous_exp) fun y => mul_nonneg hh.le (exp_pos y).le)
    (hS c.field_cont fun y => (c.field_range y).1)
  have he := rising_energy M soft (c.path_rising hw)
  have hs : ∫ y, M.H (c.path y).val ∂soft ≤
      (∫ y, clockSlope M c.W H (c.n+1) c.t (c.field y) ∂soft)+∫ y, c.slip y ∂soft := by
    rw [← integral_add (hS c.field_cont fun y => (c.field_range y).1) (c.slip_int hd hw)]
    apply integral_mono he ((hS c.field_cont fun y => (c.field_range y).1).add (c.slip_int hd hw))
    intro y
    change M.H (c.path y).val ≤ clockSlope M c.W H (c.n+1) c.t (c.field y)+
      |clockSlope M c.W H (c.n+1) c.t (c.field y)-M.H (c.path y).val|
    linarith [neg_abs_le (clockSlope M c.W H (c.n+1) c.t (c.field y)-M.H (c.path y).val)]
  have hl : clockSlope M c.W H (c.m+1) c.t (moment 1*c.h)-M.H c.mu.val ≤ c.side hd hw r := by
    apply (le_abs_self _).trans
    unfold side clockLoss
    apply le_add_of_nonneg_right
    have hq := ReplicaMetric.clock_dispersion_nonneg M c.W H c.small₃ hu c.strength_pos.le hd hdb hr
    exact add_nonneg hq (sq_nonneg _)
  have hJ : c.bulge hw = (∫ y, M.H (c.path y).val ∂soft)-M.H (c.nu hw).val := rfl
  have h₁ := c.slope
  have h₂ := (abs_le.mp ht)
  have h₃ : M.H c.mu.val-M.H (c.nu hw).val ≤ c₁*c.pen+c.q^8+2*(2*b+1)^2*(c.h^3*moment 3) :=
    energy_probe M hw fun g hg => c.probe_line hd hw hb hg
  have h₄ := c.bulge_nonneg hw
  have h₅ := mul_pos (zero_lt_one.trans_le c.amp) (pow_pos c.scale 4)
  have h₆ := c.pen_nonneg
  have hT : tailCap M d b*c.h^3 = 2*timeCap d b*(c.h^3*moment 3)+
      2*(2*b+1)^2*(c.h^3*moment 3) := by unfold tailCap;ring
  have hP : 0 ≤ 2*(2*b+1)^2*(c.h^3*moment 3) := by positivity
  have hQ : 0 ≤ 2*timeCap d b*(c.h^3*moment 3) := by positivity
  change |(∫ y, clockSlope M c.W H (c.n+1) c.t (c.h*exp y) ∂soft)-
    ∫ y, clockSlope M c.W H (c.n+1) c.t (c.field y) ∂soft| ≤ _ at ht
  have h₈ := abs_le.mp ht
  rw [hT]
  refine ⟨?_,?_,?_⟩
  · linarith only [h₁,h₈.1,h₈.2,h₃,hs,hl,hJ]
  · linarith only [h₃,hQ]
  · have h₉ := mul_nonneg (by linarith [c.rate] : 0 ≤ c₁+1) h₆
    linarith only [h₁,h₈.1,h₈.2,hs,hl,hJ,h₄,h₅,h₉,hP]

end Contact
end Rate
end Visibility
