module
public import Visibility.RateNone
public import Visibility.RankOneUpdate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
Kernels of rank one. The message operator forgets its input, so all laws near a
contact are close to one law. The quadratic penalty then controls the strength.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L] {M : SBM L} {d b r : ℝ}

section scalar
variable {u u₁ u₂ v v₁ v₂ : ℝ → ℝ} {A B A₀ q h C₃ c Bc Y : ℝ}

/-- Half of the strength loses at most the size of the slope. -/
theorem reward_half (hq : 0 < q) (hh : 0 < h) :
    reward A₀ q h-reward A₀ q (h/2) ≤ h*lift A₀ q h := by
  let a := h+q^4
  have hp : 0 < q^4 := by positivity
  have ha : 0 < a := by unfold a;positivity
  let x := √a
  let y := √(h/2+q^4)
  have hx : 0 < x := sqrt_pos.mpr ha
  have hx' : x^2 = a := sq_sqrt ha.le
  have hy : 0 ≤ y := sqrt_nonneg _
  have hy' : y^2 = h/2+q^4 := sq_sqrt (by positivity)
  have h₁ : q^4*h/(q^4+h)-q^4*(h/2)/(q^4+h/2) ≤ h*(q^4/(q^4+h))^2 := by
    have he : q^4*h/(q^4+h)-q^4*(h/2)/(q^4+h/2) = (q^4)^2*(h/2)/((q^4+h)*(q^4+h/2)) := by
      field_simp
      ring
    rw [he,div_pow,← mul_div_assoc h,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : (q^4+h)^2 ≤ 2*((q^4+h)*(q^4+h/2)) := by
      nlinarith only [show 0 ≤ q^4*(q^4+h) by positivity]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ h/2*(q^4)^2 by positivity)
    linarith only [h₃]
  have h₂ : 2*q^3*(x-y) ≤ h*(q^3/x) := by
    have h₄ : (x-y)*(x+y) = h/2 := by
      have : x^2-y^2 = h/2 := by rw [hx',hy'];unfold a;ring
      linarith only [this]
    have h₅ : (x-y)*x ≤ h/2 := by
      rcases le_total y x with hc|hc
      · have := mul_nonneg (sub_nonneg.mpr hc) hy
        linarith only [this,h₄]
      · have := mul_nonneg (sub_nonneg.mpr hc) hx.le
        linarith only [this,hh]
    rw [← mul_div_assoc,le_div_iff₀ hx]
    have := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*q^3 by positivity)
    linarith only [this]
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sqrt_nonneg A₀)
  unfold reward lift
  change √A₀*(q^4*h/(q^4+h)+2*q^3*(x-q^2))-√A₀*(q^4*(h/2)/(q^4+h/2)+2*q^3*(y-q^2)) ≤
    h*(√A₀*((q^4/(q^4+h))^2+q^3/x))
  linarith only [h₃]

/-- The quadratic penalty is paid by the slopes. -/
theorem half_step (pu : Price u u₁ u₂ A) (pv : Price v v₁ v₂ B) (hq : 0 < q) (hh : 0 < h)
    (s : Spread (fun y => v₁ (h*exp y)) c Bc Y)
    (hs : profile u v (reward A₀ q) C₃ (h/2) ≤ profile u v (reward A₀ q) C₃ h) :
    3*C₃*h ≤ 2*(slopeCost*Y+moment 1*(u₁ (moment 1*h)-c))+4*lift A₀ q h := by
  have hκ := moment_pos 1 (by norm_num)
  have hl : exp (-log 2) = 1/2 := by rw [exp_neg,exp_log (by norm_num)];norm_num
  have hσ : |-log 2| ≤ 1 := by
    rw [abs_neg,abs_of_pos (log_pos (by norm_num))]
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith only [this]
  have h₁ := pv.avg_step hh.le (-log 2)
  rw [pv.split_slope hh.le s,hl] at h₁
  have h₂ := (neg_abs_le _).trans' (neg_le_neg (centred_bound s hσ))
  have h₃ := pu.tangent (a := moment 1*(h/2)) (c := moment 1*h) (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ h/2 by positivity)
  have h₅ := reward_half (A₀ := A₀) hq hh
  have he : h*(1/2) = h/2 := by ring
  rw [he] at h₁
  unfold profile at hs
  have h₆ : 3*C₃*h*h ≤ (2*(slopeCost*Y+moment 1*(u₁ (moment 1*h)-c))+4*lift A₀ q h)*h := by
    linarith only [h₁,h₃,h₄,h₅,hs]
  exact le_of_mul_le_mul_right h₆ hh

/-- A small slope of the reward leaves only strengths below the scale of the penalty. -/
theorem lift_scale (hA : 1 ≤ A₀) (hq : 0 < q) (hq' : q ≤ 1) (hh : 0 < h)
    (hl : 2*h < lift A₀ q h) : h^2 ≤ A₀*q^4 := by
  by_contra! hn
  have hp : 0 < q^4 := by positivity
  let a := √A₀
  have ha : a^2 = A₀ := sq_sqrt (by linarith only [hA])
  have ha₀ : 0 ≤ a := sqrt_nonneg _
  have ha₁ : 1 ≤ a := one_le_sqrt.mpr hA
  have h₁ : a*q^2 < h := by
    apply lt_of_pow_lt_pow_left₀ 2 hh.le
    rw [mul_pow,ha]
    linarith only [hn]
  have h₀ : q^2 ≤ h := (le_mul_of_one_le_left (by positivity) ha₁).trans h₁.le
  have h₂ : a*(q^4/(q^4+h))^2 ≤ h := by
    have g₁ : q^4/(q^4+h) ≤ q^4/h :=
      div_le_div_of_nonneg_left hp.le hh (by linarith only [hp])
    have g₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g₁ 2) ha₀
    apply g₂.trans
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have g₃ : a*(q^4)^2 ≤ h*q^6 := by
      have := mul_le_mul_of_nonneg_right h₁.le (show 0 ≤ q^6 by positivity)
      linarith only [this]
    have g₄ : q^6 ≤ h^2 := by
      have g₅ : q^6 ≤ (q^2)^2 := by
        have := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq' : q^2 ≤ 1) hp.le
        linarith only [this]
      exact g₅.trans (pow_le_pow_left₀ (by positivity) h₀ 2)
    exact g₃.trans (mul_le_mul_of_nonneg_left g₄ hh.le)
  have h₃ : a*(q^3/√(h+q^4)) ≤ h := by
    have hx : 0 < √(h+q^4) := sqrt_pos.mpr (by positivity)
    have g₁ : √h ≤ √(h+q^4) := sqrt_le_sqrt (by linarith only [hp])
    have g₂ : q ≤ √h := le_sqrt_of_sq_le h₀
    rw [← mul_div_assoc,div_le_iff₀ hx]
    have g₃ := mul_le_mul_of_nonneg_right h₁.le hq.le
    have g₄ := mul_le_mul_of_nonneg_left (g₂.trans g₁) hh.le
    linarith only [g₃,g₄]
  unfold lift at hl
  change 2*h < a*((q^4/(q^4+h))^2+q^3/√(h+q^4)) at hl
  rw [mul_add] at hl
  linarith only [hl,h₂,h₃]
end scalar

namespace Contact
variable {D T h₁ H₁ C₃ c₁ : ℝ} {I : Type u} [Fintype I] {R : I → Side L Bool}

def flatCost (b : ℝ) := 2+2*(3*exp 1*b)^2*moment 2

section one
variable (c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁) (hd : 0 < d)
  (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)

/-- The common output of the operator. -/
def output : M.Domain := c.W.operator M c.time.le c.mu

omit [DecidableEq L] [Nonempty L] in
theorem square_add (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by linarith [sq_nonneg (x-y),sq (x-y),sq (x+y)]

theorem flat_path (hb : d < b) (hr : 1 < r) (hR : ¬Rich M) (y : ℝ) :
    radius (gap (c.path y).val c.output.val) hd b r ^ 2 ≤
      2*c.resid hd r y+2*(3*exp 1*b)^2*(c.h*exp y)^2 := by
  let x := c.path y
  have hs := c.field_range y
  have hup : M.updateLaw c.time.le x.property = M.updateLaw c.time.le c.mu.property :=
    rank_one_update M hR c.time.le x.property c.mu.property
  have h₀ : clockBP M c.W (simultaneous R) c.time.le x.property 0 = c.output.val := by
    rw [clock_bp_initial]
    change c.W.fuse (M.updateLaw c.time.le x.property) = c.W.fuse (M.updateLaw c.time.le c.mu.property)
    rw [hup]
  have h₁ := pulse_movement c.W (simultaneous R) hd hb hr (M.updateLaw c.time.le x.property)
    le_rfl hs.1 hs.2
  rw [sub_zero] at h₁
  change radius (gap (clockBP M c.W (simultaneous R) c.time.le x.property (c.field y))
    (clockBP M c.W (simultaneous R) c.time.le x.property 0)) hd b r ≤ _ at h₁
  rw [h₀] at h₁
  have h₂ := triangular hd hb hr x.val
    (clockBP M c.W (simultaneous R) c.time.le x.property (c.field y)) c.output.val
  have hb₀ := hd.trans hb
  have h₃ : 3*exp 1*b*c.field y ≤ 3*exp 1*b*(c.h*exp y) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have h₄ := radius_nonneg (gap x.val (clockBP M c.W (simultaneous R) c.time.le x.property
    (c.field y))) hd hb.le hr.le
  have h₅ : 0 ≤ 3*exp 1*b*(c.h*exp y) := by have := c.strength;positivity
  have h₆ := pow_le_pow_left₀ (radius_nonneg _ hd hb.le hr.le) (h₂.trans (add_le_add le_rfl
    (h₁.trans h₃))) 2
  apply h₆.trans ((square_add _ _).trans_eq _)
  rw [mul_pow (3*exp 1*b)]
  change 2*c.resid hd r y+_ = _
  ring

theorem flat_near (hb : d < b) (hr : 1 < r) (hR : ¬Rich M) :
    c.spreadSize hd hw r+c.offError hd hw r ^ 2 ≤
      5*(flatCost b*((∫ y, c.resid hd r y ∂soft)+c.h^2)) ∧
    radius (gap c.output.val (c.nu hw).val) hd b r ^ 2 ≤
      flatCost b*((∫ y, c.resid hd r y ∂soft)+c.h^2) := by
  let Rt := ∫ y, c.resid hd r y ∂soft
  let k := 2*(3*exp 1*b)^2
  let B := fun y => 2*c.resid hd r y+k*(c.h*exp y)^2
  have hsq : (fun y : ℝ => (c.h*exp y)^2) = fun y => c.h^2*exp (2*y) := by
    funext y
    rw [mul_pow,← exp_nat_mul]
    norm_num
  have j₁ : Integrable (fun y : ℝ => (c.h*exp y)^2) soft := by
    rw [hsq]
    exact (exp_soft (k := 2) (by norm_num)).const_mul _
  have i₁ := c.resid_int hd hw hb hr
  have iB : Integrable B soft := (i₁.const_mul 2).add (j₁.const_mul k)
  have hval : ∫ y, B y ∂soft = 2*Rt+k*(c.h^2*moment 2) := by
    have h₁ : ∫ y, B y ∂soft = (∫ y, 2*c.resid hd r y ∂soft)+∫ y, k*(c.h*exp y)^2 ∂soft :=
      integral_add (i₁.const_mul 2) (j₁.const_mul k)
    rw [h₁,integral_const_mul,integral_const_mul,hsq,integral_const_mul]
    rfl
  have hpt (y : ℝ) : radius (gap c.output.val (c.path y).val) hd b r ^ 2 ≤ B y := by
    rw [radius_symm hd hb.le hr.le]
    exact c.flat_path hd hb hr hR y
  have hp := rising_weak M soft (c.path_rising hw)
  have hm : radius (gap c.output.val (c.nu hw).val) hd b r ^ 2 ≤ ∫ y, B y ∂soft :=
    hp.square hd hb hr c.output.val iB hpt
  have hκ₂ := moment_pos 2 (by norm_num)
  have hRt : 0 ≤ Rt := c.resid_nonneg hd
  have hcost : ∫ y, B y ∂soft ≤ flatCost b*(Rt+c.h^2) := by
    rw [hval]
    unfold flatCost
    have h₁ : 0 ≤ 2*(3*exp 1*b)^2*moment 2*Rt := by positivity
    have h₂ := sq_nonneg c.h
    change 2*Rt+2*(3*exp 1*b)^2*(c.h^2*moment 2) ≤ _
    nlinarith
  have hoff : c.offError hd hw r = radius (gap c.output.val (c.nu hw).val) hd b r := by
    unfold offError
    rw [error_gap M c.W c.time.le (c.nu hw).property,radius_symm hd hb.le hr.le]
    change radius (gap (c.W.fuse (M.updateLaw c.time.le (c.nu hw).property)) _) hd b r =
      radius (gap (c.W.fuse (M.updateLaw c.time.le c.mu.property)) _) hd b r
    rw [rank_one_update M hR c.time.le (c.nu hw).property c.mu.property]
  have hsp : c.spreadSize hd hw r ≤ 4*∫ y, B y ∂soft := by
    have h₁ : Integrable (fun y => 2*B y+2*∫ z, B z ∂soft) soft :=
      (iB.const_mul 2).add (integrable_const _)
    have h₂ := integral_mono (c.spread_int hd hw hb.le hr) h₁ (fun y => by
      have h₃ := triangular hd hb hr (c.path y).val c.output.val (c.nu hw).val
      have h₄ := (pow_le_pow_left₀ (radius_nonneg _ hd hb.le hr.le) h₃ 2).trans (square_add _ _)
      have h₅ := hpt y
      rw [radius_symm hd hb.le hr.le] at h₅
      change _ ≤ 2*B y+2*∫ z, B z ∂soft
      linarith)
    have h₃ : ∫ y, (2*B y+2*∫ z, B z ∂soft) ∂soft = 4*∫ y, B y ∂soft := by
      rw [integral_add (iB.const_mul 2) (integrable_const _),integral_const_mul,integral_const,
        probReal_univ,one_smul]
      ring
    rw [h₃] at h₂
    exact h₂
  refine ⟨?_,hm.trans hcost⟩
  rw [hoff]
  linarith

omit [DecidableEq L] in
theorem flat_cost (hb : 0 < b) : 0 < flatCost b := by
  have := moment_pos 2 (by norm_num)
  unfold flatCost
  positivity

theorem flat_gap (hb : d < b) (hr : 1 < r) (hR : ¬Rich M) (hz : moment 1*c.h ≤ 1) :
    c.gapSize hd hw r ≤ (√(flatCost b)+1)*(c.err hd hw r)+
      (√(flatCost b)+3*exp 1*b*moment 1)*c.h := by
  have hb₀ := hd.trans hb
  have hf := flat_cost hb₀
  have hp := c.total_parts hd hw hb.le hr.le
  have hB := c.bulge_nonneg hw
  have hS := c.slip_nonneg
  have hT := (c.total_pos hd hw hb.le hr.le).le
  have h₁ := (c.flat_near hd hw hb hr hR).2
  have h₂ := c.left_error hd hw hb hr hz
  rw [error_gap M c.W c.time.le c.mu.property] at h₂
  change radius (gap c.mu.val c.output.val) hd b r ≤ _ at h₂
  have h₃ := triangular hd hb hr (c.nu hw).val c.output.val c.mu.val
  have e₁ := radius_symm hd hb.le hr.le (c.nu hw).val c.output.val
  have e₂ := radius_symm hd hb.le hr.le c.output.val c.mu.val
  have h₄ : √(c.side hd hw r) ≤ c.err hd hw r := sqrt_le_sqrt (by linarith only [hp.2.2.2,hS])
  have he : 0 ≤ c.err hd hw r := sqrt_nonneg _
  have he' : c.err hd hw r ^ 2 = c.total hd hw r := sq_sqrt hT
  have h₅ : radius (gap c.output.val (c.nu hw).val) hd b r ≤
      √(flatCost b)*(c.err hd hw r+c.h) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (add_nonneg he c.strength.le))
    apply h₁.trans
    rw [mul_pow,sq_sqrt hf.le]
    apply mul_le_mul_of_nonneg_left _ hf.le
    have := mul_nonneg he c.strength.le
    nlinarith only [this,he',hp.2.2.1,hB]
  change radius (gap (c.nu hw).val c.mu.val) hd b r ≤ _
  linarith only [h₂,h₃,h₄,h₅,e₁,e₂]

end one

/-- With a large quadratic penalty the strength is controlled by the errors. -/
theorem flat_strength (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : pathRate d b r < 1)
    (hR : Tuned d b (simultaneous R)) (hM : ¬Rich M) :
    ∃ C₀ B : ℝ, 0 < C₀ ∧ 0 < B ∧ ∀ h₁ H₁ C₃ : ℝ, h₁ ≤ 1 → moment 1*h₁ ≤ 1 → C₀ ≤ C₃ →
      ∀ c : Contact M (simultaneous R) d b D T h₁ H₁ C₃ c₁,
        c.h^2+c.spreadSize hd hw r+c.offError hd hw r ^ 2 ≤
            (1+10*flatCost b)*c.total hd hw r ∧
          c.gapSize hd hw r ≤ B*c.err hd hw r := by
  have hb₀ := hd.trans hb
  have hf := flat_cost hb₀
  have hκ := moment_pos 1 (by norm_num)
  have hκ₃ := moment_pos 3 (by norm_num)
  have hsc := slopeCost_pos
  let Q := readCost d b r
  let a := markCap (simultaneous R)
  let F := √(flatCost b)
  let G := F+1+3*exp 1*b*moment 1
  let P := |Q| * √(5*flatCost b)+2*|a| * √(moment 3)+1
  let C' := 2*(slopeCost*P+moment 1*(|Q| * G))
  have hF : 0 ≤ F := sqrt_nonneg _
  have hG : 0 < G := by unfold G;positivity
  have hP : 0 < P := by unfold P;positivity
  have hC' : 0 < C' := by unfold C';positivity
  refine ⟨C'+8,2*G,by positivity,by positivity,?_⟩
  intro h₁ H₁ C₃ hh₁ hκh hC c
  have hT := c.total_pos hd hw hb.le hr.le
  have hp := c.total_parts hd hw hb.le hr.le
  have hBu := c.bulge_nonneg hw
  let X := c.err hd hw r
  have hX : 0 < X := sqrt_pos.mpr hT
  have hX' : X^2 = c.total hd hw r := sq_sqrt hT.le
  have hh := c.strength
  have hh' : c.h ≤ 1 := c.width.trans hh₁
  have hz : moment 1*c.h ≤ 1 := (mul_le_mul_of_nonneg_left c.width hκ.le).trans hκh
  have near := c.flat_near hd hw hb hr hM
  have hRt : (∫ y, c.resid hd r y ∂soft) ≤ X^2 := by rw [hX'];linarith only [hp.2.2.1,hBu]
  have hoff := sq_nonneg (c.offError hd hw r)
  have hsp : c.spreadSize hd hw r ≤ 5*flatCost b*(X+c.h)^2 := by
    have : 5*flatCost b*((∫ y, c.resid hd r y ∂soft)+c.h^2) ≤ 5*flatCost b*(X+c.h)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := mul_pos hX hh
      nlinarith only [this,hRt]
    linarith only [near.1,hoff,this]
  have hY : 0 < P*(X+c.h) := mul_pos hP (by positivity)
  have hq : readCost d b r ^ 2*c.spreadSize hd hw r+
      (2*markCap (simultaneous R))^2*(c.h^3*moment 3) ≤ (P*(X+c.h))^2 := by
    change Q^2*_+(2*a)^2*_ ≤ _
    have g₁ := mul_le_mul_of_nonneg_left hsp (sq_nonneg Q)
    have g₂ : c.h^3 ≤ (X+c.h)^2 := by
      have g₃ : c.h^3 ≤ c.h^2 := by
        have := mul_le_mul_of_nonneg_left hh' (sq_nonneg c.h)
        linarith only [this]
      have := mul_pos hX hh
      nlinarith only [this,g₃,sq_nonneg X]
    have g₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g₂ hκ₃.le)
      (sq_nonneg (2*a))
    have g₄ : Q^2*(5*flatCost b)+(2*a)^2*moment 3 ≤ P^2 := by
      have e₁ : (|Q| * √(5*flatCost b))^2 = Q^2*(5*flatCost b) := by
        rw [mul_pow,sq_abs,sq_sqrt (by positivity)]
      have e₂ : (2*|a| * √(moment 3))^2 = (2*a)^2*moment 3 := by
        rw [mul_pow,sq_sqrt hκ₃.le,mul_pow,sq_abs]
        ring
      rw [← e₁,← e₂]
      have f₁ : 0 ≤ |Q| * √(5*flatCost b) := by positivity
      have f₂ : 0 ≤ 2*|a| * √(moment 3) := by positivity
      change _ ≤ (|Q| * √(5*flatCost b)+2*|a| * √(moment 3)+1)^2
      have := mul_nonneg f₁ f₂
      nlinarith only [this,f₁,f₂]
    have g₅ := mul_le_mul_of_nonneg_right g₄ (sq_nonneg (X+c.h))
    rw [mul_pow]
    linarith only [g₁,g₃,g₅]
  have hu (x i) := (hw x i).2
  have hm := c.maximal (c.h/2) (by positivity) (by linarith only [c.room,hh])
  have step := half_step (clock_price M c.W (simultaneous R) c.small₃ hu)
    (clock_price M c.W (simultaneous R) c.small₄ hu) c.scale hh
    (c.slope_spread hd hw hb.le hr hs hR hY hq) hm
  rw [clock_gain M c.W (simultaneous R) c.small₃ hu c.strength_pos.le] at step
  have hgap := c.flat_gap hd hw hb hr hM hz
  have hgap' : c.gapSize hd hw r ≤ G*(X+c.h) := by
    apply hgap.trans
    change (F+1)*X+(F+3*exp 1*b*moment 1)*c.h ≤ (F+1+3*exp 1*b*moment 1)*(X+c.h)
    have g₁ : 0 ≤ 3*exp 1*b*moment 1*X := by positivity
    linarith only [g₁,hh]
  have hav := average_gap hd hb.le hr.le hs hR c.mu (c.nu hw)
  have hav' : (simultaneous R).average c.mu.val-(simultaneous R).average (c.nu hw).val ≤
      |Q| * (G*(X+c.h)) := by
    apply (le_abs_self _).trans (hav.trans _)
    change Q*_ ≤ _
    rw [radius_symm hd hb.le hr.le]
    apply (mul_le_mul_of_nonneg_right (le_abs_self Q) (c.gap_nonneg' hd hw hb.le hr.le)).trans
    exact mul_le_mul_of_nonneg_left hgap' (abs_nonneg Q)
  have key : 3*C₃*c.h ≤ C'*(X+c.h)+4*lift c.A c.q c.h := by
    have g₁ := mul_le_mul_of_nonneg_left hav' hκ.le
    change 3*C₃*c.h ≤ 2*(slopeCost*(P*(X+c.h))+moment 1*((simultaneous R).average c.mu.val-
      (simultaneous R).average (c.nu hw).val))+4*lift c.A c.q c.h at step
    unfold C'
    linarith only [step,g₁]
  have hhX : c.h ≤ X := by
    by_contra! hn
    have g₁ : 2*c.h < lift c.A c.q c.h := by
      have g₂ := mul_le_mul_of_nonneg_right hC hh.le
      have g₃ := mul_lt_mul_of_pos_left hn hC'
      have g₄ := mul_pos hC' hh
      nlinarith only [key,g₂,g₃,g₄,hh]
    have g₂ := lift_scale c.amp c.scale c.one hh g₁
    have g₃ : c.h^2 ≤ X^2 := by rw [hX'];exact g₂.trans hp.1
    exact absurd (le_of_sq_le_sq g₃ hX.le) (not_le.mpr hn)
  have hh₂ : c.h^2 ≤ X^2 := pow_le_pow_left₀ hh.le hhX 2
  constructor
  · rw [← hX']
    have g₁ : 5*(flatCost b*((∫ y, c.resid hd r y ∂soft)+c.h^2)) ≤ 5*(flatCost b*(2*X^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hf.le
      linarith only [hRt,hh₂]
    linarith only [near.1,g₁,hh₂]
  · have := mul_le_mul_of_nonneg_left hhX hG.le
    change _ ≤ 2*G*X
    linarith only [hgap',this]
end Contact
end Rate
end Visibility
