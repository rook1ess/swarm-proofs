module
public import Visibility.RateJump

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Near-maximality in both sizes orders the potentials of the two laws at a contact,
in the direction opposite to the order of the laws.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L} {d b r : ℝ}

theorem window_nonneg {v v₁ v₂ : ℝ → ℝ} {B n z s : ℝ} (p : Price v v₁ v₂ B) (hn : 0 < n)
    (hs : 0 < s) (hz : s ≤ z) : 0 ≤ window v₁ v₂ n z s := by
  have hm := sub_nonneg.mpr (p.mono (a := z-s) (c := z+s) (by linarith) (by linarith))
  unfold window
  positivity

namespace Contact
variable {D T h₁ H₁ C₃ c₁ K C₀ t ε : ℝ} {I : Type u} [Fintype I] {R : I → Side L Bool}

/-- Near-maximality when one vertex is removed from either network. The second network
is compared at the density that keeps the parameter of every edge. -/
structure Jumps (c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁) (ε : ℝ) : Prop where
  first : -ε ≤ ((c.m+1:ℕ):ℝ)*(priceGraph M c.W (simultaneous R) (c.m+1) c.t (moment 1*c.h)-
    priceGraph M c.W (simultaneous R) c.m c.t (moment 1*c.h))
  second : ((c.n+1:ℕ):ℝ)*(avg (priceGraph M c.W (simultaneous R) (c.n+1) c.t) c.h-
      avg (priceGraph M c.W (simultaneous R) c.n (oldDensity c.n c.t)) c.h) ≤
    ((c.n+1:ℕ):ℝ)*(priceGraph M c.W (simultaneous R) (c.m+1) c.t (moment 1*c.h)-
      priceGraph M c.W (simultaneous R) (c.m+1) (oldDensity c.n c.t) (moment 1*c.h))+ε
  level : avg (priceGraph M c.W (simultaneous R) (c.n+1) c.t) c.h ≤
    priceGraph M c.W (simultaneous R) (c.m+1) c.t (moment 1*c.h)

section one
variable (c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁) (hd : 0 < d)
  (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

include hd hw in
/-- The increments of the second price are paid by the slope of the first. -/
theorem jump_average (hb : d ≤ b) (hr : 1 ≤ r) (hε : 0 ≤ ε) (j : Jumps c ε) :
    ((c.n+1:ℕ):ℝ)*avg (priceGraph M c.W (simultaneous R) (c.n+1) c.t) c.h-
      c.n*avg (priceGraph M c.W (simultaneous R) c.n (oldDensity c.n c.t)) c.h ≤
    priceGraph M c.W (simultaneous R) (c.m+1) c.t (moment 1*c.h)+
      c.t*(M.H c.mu.val+c.err hd hw r ^ 2)+
      (T*(2*(T*edgeCost d b))/((c.m+1:ℕ):ℝ)+T*timeCap d b/((c.n+1:ℕ):ℝ)+ε) := by
  let S := simultaneous R
  let a := avg (priceGraph M c.W S (c.n+1) c.t) c.h
  let a' := avg (priceGraph M c.W S c.n (oldDensity c.n c.t)) c.h
  let P := priceGraph M c.W S (c.m+1) c.t (moment 1*c.h)
  let P' := priceGraph M c.W S (c.m+1) (oldDensity c.n c.t) (moment 1*c.h)
  have hn := count_pos c.n
  have hn₁ : (0:ℝ) < ((c.n+1:ℕ):ℝ) := count_pos _
  have hm₁ : (0:ℝ) < ((c.m+1:ℕ):ℝ) := count_pos _
  have ht := c.time
  have hE := cost_pos hd c.small₁.hpos
  have hs := old_pos ht hn
  have hl := old_lt ht c.n
  have h₁ := time_upper M c.W S hd hw c.strength_pos.le c.small₃ hs hl
  have hcap := slope_cap M c.W S hd hw c.small₃ c.strength_pos.le
  have hside : clockSlope M c.W S (c.m+1) c.t (moment 1*c.h)-M.H c.mu.val ≤ c.err hd hw r ^ 2 := by
    have h₂ := (c.total_parts hd hw hb hr).2.2.2
    have h₃ := c.slip_nonneg
    have h₄ : clockSlope M c.W S (c.m+1) c.t (moment 1*c.h)-M.H c.mu.val ≤ c.side hd hw r := by
      apply (le_abs_self _).trans
      unfold side clockLoss
      apply le_add_of_nonneg_right
      exact add_nonneg (ReplicaMetric.clock_dispersion_nonneg M c.W S c.small₃
        (fun a i => (hw a i).2) c.strength_pos.le hd hb hr) (sq_nonneg _)
    unfold err
    rw [Real.sq_sqrt (c.total_pos hd hw hb hr).le]
    linarith
  have hgap : c.t-oldDensity c.n c.t = c.t/((c.n+1:ℕ):ℝ) := by
    rw [old_gap]
    push_cast
    ring
  change P-P' ≤ _ at h₁
  rw [hgap] at h₁
  let Sl := clockSlope M c.W S (c.m+1) c.t (moment 1*c.h)
  let e := 2*(c.t*edgeCost d b)/((c.m+1:ℕ):ℝ)
  have he : 0 ≤ e := by unfold e;positivity
  change P-P' ≤ c.t/((c.n+1:ℕ):ℝ)*(Sl+e) at h₁
  have h₂ : ((c.n+1:ℕ):ℝ)*(a-a') ≤ ((c.n+1:ℕ):ℝ)*(P-P')+ε := j.second
  have h₃ : ((c.n+1:ℕ):ℝ) = c.n+1 := by push_cast;ring
  have h₄ : c.n*(a-a') ≤ c.n*(P-P')+ε := by
    have h₅ : a-a' ≤ P-P'+ε/((c.n+1:ℕ):ℝ) := by
      have h₆ : ((c.n+1:ℕ):ℝ)*(P-P'+ε/((c.n+1:ℕ):ℝ)) = ((c.n+1:ℕ):ℝ)*(P-P')+ε := by field_simp
      rw [← h₆] at h₂
      exact le_of_mul_le_mul_left h₂ hn₁
    have h₆ := mul_le_mul_of_nonneg_left h₅ hn.le
    have h₇ : c.n*(ε/((c.n+1:ℕ):ℝ)) ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ hn₁,h₃]
      nlinarith
    linarith
  have h₅ : c.n*(P-P') ≤ c.t*(Sl+e)+c.t*timeCap d b/((c.n+1:ℕ):ℝ) := by
    have h₆ := mul_le_mul_of_nonneg_left h₁ hn.le
    have h₇ : c.n*(c.t/((c.n+1:ℕ):ℝ)*(Sl+e)) = c.t*(Sl+e)-c.t*(Sl+e)/((c.n+1:ℕ):ℝ) := by
      rw [h₃]
      field_simp
      ring
    have h₈ : -(c.t*(Sl+e))/((c.n+1:ℕ):ℝ) ≤ c.t*timeCap d b/((c.n+1:ℕ):ℝ) := by
      apply div_le_div_of_nonneg_right _ hn₁.le
      have h₉ := (abs_le.mp hcap).1
      change -timeCap d b ≤ Sl at h₉
      have : 0 ≤ c.t*(Sl+e+timeCap d b) := mul_nonneg ht.le (by linarith)
      linarith
    rw [neg_div] at h₈
    linarith
  have h₆ : c.t*timeCap d b/((c.n+1:ℕ):ℝ) ≤ T*timeCap d b/((c.n+1:ℕ):ℝ) := by
    have := timeCap_pos hd c.small₁.hpos
    have := c.top
    gcongr
  have h₇ : c.t*e ≤ T*(2*(T*edgeCost d b))/((c.m+1:ℕ):ℝ) := by
    have h₈ := c.top
    have hT := ht.trans_le h₈
    calc
      _ = c.t*(2*(c.t*edgeCost d b))/((c.m+1:ℕ):ℝ) := by unfold e;ring
      _ ≤ _ := by gcongr
  have h₈ : c.t*(Sl+e) ≤ c.t*(M.H c.mu.val+c.err hd hw r ^ 2)+c.t*e := by
    have : c.t*Sl ≤ c.t*(M.H c.mu.val+c.err hd hw r ^ 2) :=
      mul_le_mul_of_nonneg_left (by change Sl-_ ≤ _ at hside;linarith) ht.le
    linarith
  have h₉ : a ≤ P := j.level
  change ((c.n+1:ℕ):ℝ)*a-c.n*a' ≤ P+_+_
  have h₁₀ : ((c.n+1:ℕ):ℝ)*a = c.n*a+a := by rw [h₃];ring
  rw [h₁₀]
  linarith

theorem winV_nonneg {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (y : ℝ) : 0 ≤ c.winV hw γ y := by
  have hz : 0 < c.h*exp y := mul_pos c.strength (exp_pos y)
  exact window_nonneg (clock_price M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2))
    (count_pos (c.n+1)) (mul_pos hγ hz) (mul_le_of_le_one_left hz.le hγ')

/-- The increments of the second price pay the root functional at the mean of its laws. -/
theorem root_average (hb : d ≤ b) (hr : 1 < r) {B C₁ γ : ℝ} (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hi : Integrable (c.winV hw γ) soft)
    (hstar : ∀ z s : ℝ, 0 < s → s ≤ z → z ≤ 1 →
      c.W.potential M c.t (c.nu hw).val+c.t*M.H (c.nu hw).val ≤
        starJump M c.W (simultaneous R) c.n c.t z+ε+
          B*(windowSize M c.W (simultaneous R) c.small₄ (fun a i => (hw a i).2) z s+
            radius (gap (clockLaw M c.W (simultaneous R) (c.n+1) c.t z) (c.nu hw).val) hd b r ^ 2+z))
    (hfloor : ∀ z : ℝ, 0 ≤ z → c.W.potential M c.t (c.nu hw).val+c.t*M.H (c.nu hw).val ≤
      starJump M c.W (simultaneous R) c.n c.t z+C₁) (hε : 0 ≤ ε) :
    c.W.potential M c.t (c.nu hw).val+c.t*M.H (c.nu hw).val ≤
      (((c.n+1:ℕ):ℝ)*avg (priceGraph M c.W (simultaneous R) (c.n+1) c.t) c.h-
        c.n*avg (priceGraph M c.W (simultaneous R) c.n (oldDensity c.n c.t)) c.h)+ε+
      B*((∫ y, c.winV hw γ y ∂soft)+c.spreadSize hd hw r+moment 1*c.h)+C₁*(c.h^3*moment 3) := by
  let S := simultaneous R
  let Q := c.W.potential M c.t (c.nu hw).val+c.t*M.H (c.nu hw).val
  have hh := c.strength
  have hu (a i) := (hw a i).2
  have hz (y : ℝ) : 0 < c.h*exp y := mul_pos hh (exp_pos y)
  let f₁ := fun y => ((c.n+1:ℕ):ℝ)*priceGraph M c.W S (c.n+1) c.t (c.h*exp y)
  let f₂ := fun y => (c.n:ℝ)*priceGraph M c.W S c.n (oldDensity c.n c.t) (c.h*exp y)
  let g₁ := fun y => c.winV hw γ y
  let g₂ := fun y => radius (gap (c.path y).val (c.nu hw).val) hd b r ^ 2
  let g₃ := fun y => c.h*exp y
  let g₄ := fun y => (c.h*exp y)^3
  have i₁ : Integrable f₁ soft := ((clock_price M c.W S c.small₄ hu).value_int hh.le).const_mul _
  have i₂ : Integrable f₂ soft := ((clock_price M c.W S (old_small c.small₂ c.time) hu).value_int
    hh.le).const_mul _
  have j₂ : Integrable g₂ soft := c.spread_int hd hw hb hr
  have j₃ : Integrable g₃ soft := by
    have h := (exp_soft (k := 1) (by norm_num)).const_mul c.h
    simpa only [one_mul] using h
  have j₄ : Integrable g₄ soft := cube_int c.h
  have hpoint (y : ℝ) : Q ≤ (f₁ y-f₂ y)+(ε+(B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y)) := by
    have hw₀ := c.winV_nonneg hw hγ hγ' y
    have hg₂ : 0 ≤ g₂ y := sq_nonneg _
    have hg₃ : 0 ≤ g₃ y := (hz y).le
    rcases le_total (c.h*exp y) 1 with hy|hy
    · have h₁ := hstar _ _ (mul_pos hγ (hz y)) (mul_le_of_le_one_left (hz y).le hγ') hy
      have he : c.field y = c.h*exp y := min_eq_left hy
      have h₂ : clockLaw M c.W S (c.n+1) c.t (c.h*exp y) = (c.path y).val := by
        change _ = clockLaw M c.W S (c.n+1) c.t (c.field y)
        rw [he]
      rw [h₂] at h₁
      have h₃ : 0 ≤ C₁*g₄ y := mul_nonneg hC₁ (pow_nonneg (hz y).le 3)
      change Q ≤ (f₁ y-f₂ y)+ε+B*(g₁ y+g₂ y+g₃ y) at h₁
      linarith
    · have h₁ := hfloor _ (hz y).le
      change Q ≤ (f₁ y-f₂ y)+C₁ at h₁
      have h₂ : 1 ≤ g₄ y := one_le_pow₀ hy
      have h₃ : C₁*1 ≤ C₁*g₄ y := mul_le_mul_of_nonneg_left h₂ hC₁
      have h₄ : 0 ≤ B*(g₁ y+g₂ y+g₃ y) :=
        mul_nonneg hB (add_nonneg (add_nonneg hw₀ hg₂) hg₃)
      linarith
  have k₁ : Integrable (fun y => g₁ y+g₂ y+g₃ y) soft := (hi.add j₂).add j₃
  have k₂ : Integrable (fun y => B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y) soft :=
    (k₁.const_mul B).add (j₄.const_mul C₁)
  have k₃ : Integrable (fun y => ε+(B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y)) soft :=
    (integrable_const ε).add k₂
  have hint := integral_mono (integrable_const Q) ((i₁.sub i₂).add k₃) hpoint
  have e₁ : ∫ y, (g₁ y+g₂ y+g₃ y) ∂soft =
      (∫ y, c.winV hw γ y ∂soft)+c.spreadSize hd hw r+moment 1*c.h := by
    have h₁ : ∫ y, (g₁ y+g₂ y+g₃ y) ∂soft = (∫ y, (g₁ y+g₂ y) ∂soft)+∫ y, g₃ y ∂soft :=
      integral_add (hi.add j₂) j₃
    have h₂ : ∫ y, (g₁ y+g₂ y) ∂soft = (∫ y, g₁ y ∂soft)+∫ y, g₂ y ∂soft := integral_add hi j₂
    have h₃ : ∫ y, g₃ y ∂soft = moment 1*c.h := by
      unfold g₃ moment
      rw [integral_const_mul,mul_comm]
      simp only [one_mul]
    rw [h₁,h₂,h₃]
    rfl
  have e₂ : ∫ y, (B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y) ∂soft =
      B*((∫ y, c.winV hw γ y ∂soft)+c.spreadSize hd hw r+moment 1*c.h)+C₁*(c.h^3*moment 3) := by
    have h₁ : ∫ y, (B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y) ∂soft =
        (∫ y, B*(g₁ y+g₂ y+g₃ y) ∂soft)+∫ y, C₁*g₄ y ∂soft :=
      integral_add (k₁.const_mul B) (j₄.const_mul C₁)
    rw [h₁,integral_const_mul,integral_const_mul,e₁,cube_mean]
  have e₃ : ∫ y, (ε+(B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y)) ∂soft =
      ε+(B*((∫ y, c.winV hw γ y ∂soft)+c.spreadSize hd hw r+moment 1*c.h)+
        C₁*(c.h^3*moment 3)) := by
    have h₁ : ∫ y, (ε+(B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y)) ∂soft =
        (∫ _, ε ∂soft)+∫ y, (B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y) ∂soft :=
      integral_add (integrable_const ε) k₂
    rw [h₁,e₂,integral_const,probReal_univ,one_smul]
  have e₄ : ∫ y, (f₁ y-f₂ y) ∂soft =
      ((c.n+1:ℕ):ℝ)*avg (priceGraph M c.W S (c.n+1) c.t) c.h-
        c.n*avg (priceGraph M c.W S c.n (oldDensity c.n c.t)) c.h := by
    rw [integral_sub i₁ i₂]
    unfold f₁ f₂
    rw [integral_const_mul,integral_const_mul]
    rfl
  have e₅ : ∫ y, ((f₁ y-f₂ y)+(ε+(B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y))) ∂soft =
      (∫ y, (f₁ y-f₂ y) ∂soft)+∫ y, (ε+(B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y)) ∂soft :=
    integral_add (i₁.sub i₂) k₃
  rw [integral_const,probReal_univ,one_smul] at hint
  have hint' : Q ≤ ∫ y, ((f₁ y-f₂ y)+(ε+(B*(g₁ y+g₂ y+g₃ y)+C₁*g₄ y))) ∂soft := hint
  rw [e₅,e₄,e₃] at hint'
  change Q ≤ _
  linarith

end one

section family
variable {U : Ultrafilter ℕ} {c : ℕ → Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁} {hd : 0 < d}
  {hw : ∀ a i, M.kernel a i ∈ Set.Icc d b}

/-- For a suitable relative width every window is small along the contacts. -/
theorem burden_small (hb : d ≤ b) (hr : 1 ≤ r) (e : ∀ i, Estimates (c i) hd hw r K)
    (hA : Tendsto (fun i => (c i).A) U atTop) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/2 ∧ ∀ᶠ i in (U : Filter ℕ),
      burden (c i).q (c i).h (K*((c i).err hd hw r+(c i).gapSize hd hw r)) γ ≤ ε := by
  have hK : 0 ≤ K := (e 0).pos.le.trans (e 0).top
  have hb₀ := hd.trans_le hb
  let P := K*(K+2*b)
  have hP : 0 ≤ P := by unfold P;positivity
  have hy (i) : K*((c i).err hd hw r+(c i).gapSize hd hw r) ≤ P :=
    mul_le_mul_of_nonneg_left (add_le_add (e i).top (gap_cap hd hb hr _ _)) hK
  let γ := min (1/2) (ε/(2*(P^2+1)))
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  refine ⟨γ,hγ,min_le_left _ _,?_⟩
  have hr' := inverse_root hA
  have hlim : Tendsto (fun i => (K*(1/√(c i).A))^2+√(2*K*P^3*(1/√(c i).A)^3)+γ*P^2+
      (2*K*P^2*(1/√(c i).A)^3)/γ+(4*P^2*(1/√(c i).A))/γ) U (𝓝 (γ*P^2)) := by
    have g₁ := (hr'.const_mul K).pow 2
    have g₂ := ((hr'.pow 3).const_mul (2*K*P^3)).sqrt
    have g₃ := ((hr'.pow 3).const_mul (2*K*P^2)).div_const γ
    have g₄ := (hr'.const_mul (4*P^2)).div_const γ
    have g := (((g₁.add g₂).add_const (γ*P^2)).add g₃).add g₄
    simpa using g
  have hv : γ*P^2 < ε := by
    have g₁ : γ ≤ ε/(2*(P^2+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at g₁
    nlinarith
  filter_upwards [hlim.eventually_lt_const hv,hA.eventually_gt_atTop 0,
    (hr'.const_mul P).eventually_le_const (show P*0 < 1/4 by norm_num)] with i h₁ h₂ h₃
  refine le_trans ?_ h₁.le
  have hX := (e i).pos.le
  apply burden_bound (c i).scale (c i).strength
    (mul_nonneg hK (add_nonneg hX ((c i).gap_nonneg' hd hw hb hr))) hγ hP hK (by positivity) (hy i)
    (lift_small h₂ ((e i).lift.trans (hy i))) h₃
  have h₄ := size_small h₂ one_pos hX (by rw [one_mul];exact (e i).amp)
  refine h₄.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [sqrt_one,div_one,one_mul]
  exact (e i).top

/-- The potentials of the two laws are ordered against the order of the laws. -/
theorem potential_gap (hb : d < b) (hr : 1 < r) (e : ∀ i, Estimates (c i) hd hw r K)
    (hX : Tendsto (fun i => (c i).err hd hw r) U (𝓝 0)) (hA : Tendsto (fun i => (c i).A) U atTop)
    (hD : 0 < D) (hT : 0 < T) (hC₀ : 0 < C₀) (hc : WindowControl.{0} M R hd hw C₀ D T 1 r)
    (hκ : moment 1*h₁ ≤ 1/2) {ω : ℕ → ℝ} (hω : ∀ i, 0 ≤ ω i) (hω₀ : Tendsto ω U (𝓝 0))
    (j : ∀ i, Jumps (c i) (ω i)) (hε : 0 < ε) :
    ∀ᶠ i in (U : Filter ℕ), (c i).W.potential M (c i).t ((c i).nu hw).val ≤
      (c i).W.potential M (c i).t (c i).mu.val+ε := by
  have hκ₀ := moment_pos 1 (by norm_num)
  have hκ₃ := moment_pos 3 (by norm_num)
  have hK : 0 ≤ K := (e 0).pos.le.trans (e 0).top
  have hb₁ : 1 ≤ b := (c 0).small₁.top
  have hε₁ : 0 < ε/8 := by positivity
  obtain ⟨B₁,hB₁,h₁⟩ := jump_window (M := M) hb.le hr hD.le hT hC₀ hc hε₁
  obtain ⟨B₂,hB₂,h₂⟩ := star_window.{0} M R hd hw hb.le hb₁ hr hD.le hT hC₀ hc hε₁
  obtain ⟨C₁,hC₁,h₃⟩ := star_floor (M := M) (simultaneous R) hd hw T
  let η := ε/(8*(B₁+B₂+1)*(K+1))
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨γ,hγ,hγ',hbur⟩ := burden_small hb.le hr.le e hA hη
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp h₁
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp h₂
  have hH := strength_zero e hX
  have hq := scale_zero e hX
  let rest := fun i => B₁*(moment 1*(c i).h)+B₂*(K*(c i).err hd hw r ^ 2+moment 1*(c i).h)+
    C₁*((c i).h^3*moment 3)+(T*(2*(T*edgeCost d b))*(c i).q^8+T*timeCap d b*(c i).q^8+ω i)+ω i+
      T*(K+1)*(c i).err hd hw r ^ 2
  have hrest : Tendsto rest U (𝓝 0) := by
    have g₁ := (hH.const_mul (moment 1)).const_mul B₁
    have g₂ := (((hX.pow 2).const_mul K).add (hH.const_mul (moment 1))).const_mul B₂
    have g₃ := ((hH.pow 3).mul_const (moment 3)).const_mul C₁
    have g₄ := ((hq.const_mul (T*(2*(T*edgeCost d b)))).add (hq.const_mul (T*timeCap d b))).add hω₀
    have g₅ := (hX.pow 2).const_mul (T*(K+1))
    have g := ((((g₁.add g₂).add g₃).add g₄).add hω₀).add g₅
    simpa using g
  filter_upwards [hbur,sizes_large e hX (max N₁ N₂),
    hrest.eventually_lt_const (by positivity : 0 < ε/4)] with i hi hs hri
  have hm : N₁ ≤ (c i).m := (le_max_left _ _).trans hs.1
  have hn : N₂ ≤ (c i).n := (le_max_right _ _).trans hs.2
  let μ := (c i).mu.val
  let ν := ((c i).nu hw).val
  let pot := fun ρ => (c i).W.potential M (c i).t ρ
  have hz := (c i).strength_pos
  have hz₁ : moment 1*(c i).h ≤ 1 := by
    have := (mul_le_mul_of_nonneg_left (c i).width hκ₀.le).trans hκ
    linarith
  have hs₀ : 0 < moment 1*γ*(c i).h/2 := by have := (c i).strength;positivity
  have hs₁ : moment 1*γ*(c i).h/2 ≤ moment 1*(c i).h := by
    have h₄ : moment 1*γ*(c i).h/2 = moment 1*(c i).h*(γ/2) := by ring
    rw [h₄]
    exact mul_le_of_le_one_right hz.le (by linarith)
  have up : priceJump M (c i).W (simultaneous R) (c i).m (c i).t (moment 1*(c i).h) ≤
      pot μ+ε/8+B₁*((c i).winU hw γ+moment 1*(c i).h) :=
    hN₁ (c i).m hm (c i).t (c i).time (c i).top (c i).small₁ (c i).W (c i).mom _ _ hs₀ hs₁ hz₁
  have hi₂ := (e i).winV γ hγ hγ'
  have lo := (c i).root_average hd hw hb.le hr hB₂.le hC₁ hγ (by linarith) hi₂.1
    (fun z s h₄ h₅ h₆ => hN₂ (c i).n hn (c i).t (c i).time (c i).top (c i).small₂ (c i).W (c i).mom
      ((c i).nu hw).val ((c i).nu hw).property z s h₄ h₅ h₆)
    (fun z h₄ => h₃ (c i).n (c i).t (c i).time (c i).top (c i).small₂ (c i).W z h₄
      ((c i).nu hw).val ((c i).nu hw).property) hε₁.le
  have mid := (c i).jump_average hd hw hb.le hr.le (hω i) (j i)
  let P := priceGraph M (c i).W (simultaneous R) ((c i).m+1) (c i).t (moment 1*(c i).h)
  let P₀ := priceGraph M (c i).W (simultaneous R) (c i).m (c i).t (moment 1*(c i).h)
  have hP : P ≤ pot μ+ε/8+B₁*((c i).winU hw γ+moment 1*(c i).h)+ω i := by
    have h₄ : (((c i).m+1:ℕ):ℝ)*P-(c i).m*P₀ ≤ _ := up
    have h₅ : -(ω i) ≤ (((c i).m+1:ℕ):ℝ)*(P-P₀) := (j i).first
    have hm₀ := count_pos (c i).m
    have h₆ : (((c i).m+1:ℕ):ℝ) = (c i).m+1 := by push_cast;ring
    rw [h₆] at h₄ h₅
    have h₇ : (c i).m*(P₀-P) ≤ ω i := by
      have h₈ : P₀-P ≤ ω i/((c i).m+1) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h₉ := mul_le_mul_of_nonneg_left h₈ hm₀.le
      have h₁₀ : (c i).m*(ω i/((c i).m+1)) ≤ ω i := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        nlinarith [hω i]
      linarith
    linarith
  have hU₁ : B₁*(c i).winU hw γ ≤ B₁*(K*η) :=
    mul_le_mul_of_nonneg_left (((e i).winU γ hγ hγ').trans
      (mul_le_mul_of_nonneg_left hi hK)) hB₁.le
  have hV₁ : B₂*(∫ y, (c i).winV hw γ y ∂soft) ≤ B₂*(K*η) :=
    mul_le_mul_of_nonneg_left (hi₂.2.trans (mul_le_mul_of_nonneg_left hi hK)) hB₂.le
  have hη' : (B₁+B₂)*(K*η) ≤ ε/8 := by
    have h₄ : ε/8 = (B₁+B₂+1)*((K+1)*η) := by unfold η;field_simp
    rw [h₄]
    have h₅ : K*η ≤ (K+1)*η := by nlinarith
    exact mul_le_mul (by linarith) h₅ (by positivity) (by positivity)
  have hnear : B₂*(c i).spreadSize hd hw r ≤ B₂*(K*(c i).err hd hw r ^ 2) :=
    mul_le_mul_of_nonneg_left (e i).near hB₂.le
  have hen : (c i).t*(M.H μ-M.H ν) ≤ T*(K*(c i).err hd hw r ^ 2) := by
    have h₄ := (abs_le.mp (e i).energy).1
    have h₅ : M.H μ-M.H ν ≤ K*(c i).err hd hw r ^ 2 := by
      change -(K*(c i).err hd hw r ^ 2) ≤ M.H ν-M.H μ at h₄
      linarith
    have h₆ : 0 ≤ K*(c i).err hd hw r ^ 2 := mul_nonneg hK (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left h₅ (c i).time.le).trans
      (mul_le_mul_of_nonneg_right (c i).top h₆)
  have hx2 : (c i).t*(c i).err hd hw r ^ 2 ≤ T*(c i).err hd hw r ^ 2 :=
    mul_le_mul_of_nonneg_right (c i).top (sq_nonneg _)
  have hE := cost_pos hd (c i).small₁.hpos
  have hTc := timeCap_pos hd (c i).small₁.hpos
  have d₁ : T*(2*(T*edgeCost d b))/(((c i).m+1:ℕ):ℝ) ≤ T*(2*(T*edgeCost d b))*(c i).q^8 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (c i).count₁ (by positivity)
  have d₂ : T*timeCap d b/(((c i).n+1:ℕ):ℝ) ≤ T*timeCap d b*(c i).q^8 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (c i).count₂ (by positivity)
  change pot ν+(c i).t*M.H ν ≤ _ at lo
  change _ ≤ P+(c i).t*(M.H μ+(c i).err hd hw r ^ 2)+_ at mid
  change pot ν ≤ pot μ+ε
  have hri' : B₁*(moment 1*(c i).h)+B₂*(K*(c i).err hd hw r ^ 2+moment 1*(c i).h)+
    C₁*((c i).h^3*moment 3)+(T*(2*(T*edgeCost d b))*(c i).q^8+T*timeCap d b*(c i).q^8+ω i)+ω i+
      T*(K+1)*(c i).err hd hw r ^ 2 < ε/4 := hri
  linarith only [lo,mid,hP,hU₁,hV₁,hη',hnear,hen,hx2,d₁,d₂,hri',hε]

end family
end Contact
end Rate
end Visibility
