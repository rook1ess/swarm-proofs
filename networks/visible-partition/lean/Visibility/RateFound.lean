module
public import Visibility.RatePeak

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! Every almost maximal state is a contact. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]
  {M : SBM L} {Z : Type u} [Fintype Z] {H : Side L Z}
  {d b D T h₁ C₃ A δ X₀ τ : ℝ} {k₀ k₁ N₀ N₁ : ℕ} {σ : Bool}

/-- The strength of the rare marks. -/
def rare (d b : ℝ) (k₁ N₁ : ℕ) :=
  1/(2*k₁*((2*b+1)^2+((b+1)^2+columnCap N₁ d b)+markCost d b^2)+2*N₁*b+2*(b+1))

namespace Peak
variable {J : Type} [Fintype J] {W : Side L J} {κ₀ : ℝ} {a c : ℕ} [NeZero a] [NeZero c] {t h : ℝ}
  (S : Scheme M H d b D T h₁ C₃ A δ X₀ k₀ k₁ N₀ N₁)
  (P : Peak M H σ A δ C₃ (markCost d b+1) X₀ (launch d b A k₁) T (2*h₁) τ k₀ k₁ N₀ N₁ W κ₀ a c t h)
include S P

omit [DecidableEq L] [Nonempty L] in
theorem time_pos : 0 < t := S.start_pos.trans_le P.time.1

omit [Nonempty L] in
theorem bound : 0 < 2*(t*coinCap d b)-A*grade k₁^4/2-C₃/2*h^2-
    bar ((markCost d b+1)*t+κ₀-X₀)+rank δ N₁ (upper σ a c) :=
  P.pos.trans_le (S.upper_bound W κ₀ P.low P.start P.high (P.time_pos S) P.time.2 P.strength.1)

omit [DecidableEq L] [Nonempty L] in
theorem signs : 0 ≤ A*grade k₁^4/2 ∧ 0 ≤ C₃/2*h^2 ∧ rank δ N₁ (upper σ a c) ≤ 0 ∧
    2*(t*coinCap d b) ≤ 2*(T*coinCap d b) := by
  have g₁ := S.amp_pos
  have g₂ := grade_nonneg k₁
  have g₃ := S.penalty
  have g₄ := mul_le_mul_of_nonneg_right P.time.2 S.coin.le
  exact ⟨by positivity,by positivity,rank_nonpos S.rate.le P.stop,by linarith only [g₄]⟩

omit [Nonempty L] in
theorem late : 2*launch d b A k₁ < t := by
  have h := P.bound S
  have hs := P.signs S
  have hb := bar_nonneg ((markCost d b+1)*t+κ₀-X₀)
  exact S.lift_time (by linarith only [h,hs.2.1,hs.2.2.1,hb])

omit [Nonempty L] in
theorem early : t < T := by
  apply lt_of_le_of_ne P.time.2
  rintro rfl
  have h := P.bound S
  have hs := P.signs S
  have hb : bar ((markCost d b+1)*t-X₀) ≤ bar ((markCost d b+1)*t+κ₀-X₀) :=
    bar_mono (by linarith [P.budget])
  have hl := S.late
  linarith only [h,hs.1,hs.2.1,hs.2.2.1,hb,hl]

omit [Nonempty L] in
theorem more_low : k₀ < lower σ a c := by
  apply lt_of_le_of_ne P.low
  intro he
  have ho := S.order_all P.low P.start
  have h := value_upper M W H σ (δ := δ) (N := N₁) (markCost d b+1) X₀ κ₀ a c S.low S.kernel
    (S.small_at ho.1 (P.time_pos S) P.time.2) (S.small_at ho.2 (P.time_pos S) P.time.2)
    (P.time_pos S).le P.strength.1 S.penalty S.amp S.amp'
  rw [← he] at h
  have hs := P.signs S
  have hb := bar_nonneg ((markCost d b+1)*t+κ₀-X₀)
  have hf := S.first
  have hp := P.pos
  linarith only [h,hs.2.1,hs.2.2.1,hs.2.2.2,hb,hf,hp]

omit [Nonempty L] in
theorem more_start : N₀ < upper σ a c := by
  apply lt_of_le_of_ne P.start
  intro he
  have h := P.bound S
  rw [← he] at h
  have hs := P.signs S
  have hb := bar_nonneg ((markCost d b+1)*t+κ₀-X₀)
  have hl := S.last
  linarith only [h,hs.1,hs.2.1,hs.2.2.2,hb,hl]

omit [Nonempty L] in
theorem budget_le : exp κ₀ ≤ D := by
  by_contra! hn
  have h := P.bound S
  have hs := P.signs S
  have hB : 0 ≤ markCost d b+1 := by
    have := S.low
    unfold markCost
    positivity
  have hb : bar (κ₀-X₀) ≤ bar ((markCost d b+1)*t+κ₀-X₀) :=
    bar_mono (by linarith [mul_nonneg hB (P.time_pos S).le])
  have hw := S.wide κ₀ hn
  linarith only [h,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hb,hw]

omit [Nonempty L] in
theorem width_le : h ≤ h₁ := by
  by_contra! hn
  have h' := P.bound S
  have hs := P.signs S
  have hb := bar_nonneg ((markCost d b+1)*t+κ₀-X₀)
  have hq : h₁^2 ≤ h^2 := pow_le_pow_left₀ S.strength.le hn.le 2
  have hp := S.penalty
  have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ C₃/2 by positivity)
  have hc := S.cap
  linarith only [h',hs.1,hs.2.2.1,hs.2.2.2,hb,hm,hc]

omit [Nonempty L] in
theorem prices : Price (priceGraph M W H a t)
      (clockGain M W H (S.small_at (S.order_all P.low P.start).1 (P.time_pos S) P.time.2)
        (fun x i => (S.kernel x i).2))
      (clockBend M W H (S.small_at (S.order_all P.low P.start).1 (P.time_pos S) P.time.2)
        (fun x i => (S.kernel x i).2)) (markCap H) ∧
    Price (priceGraph M W H c t)
      (clockGain M W H (S.small_at (S.order_all P.low P.start).2 (P.time_pos S) P.time.2)
        (fun x i => (S.kernel x i).2))
      (clockBend M W H (S.small_at (S.order_all P.low P.start).2 (P.time_pos S) P.time.2)
        (fun x i => (S.kernel x i).2)) (markCap H) :=
  ⟨clock_price _ _ _ _ _,clock_price _ _ _ _ _⟩

omit [DecidableEq L] [Nonempty L] S in
theorem maximal {h' : ℝ} (hh : 0 ≤ h') (hh' : h' ≤ 2*h₁) :
    profile (priceGraph M W H a t) (priceGraph M W H c t) (reward A (grade (lower σ a c))) C₃ h' ≤
      profile (priceGraph M W H a t) (priceGraph M W H c t) (reward A (grade (lower σ a c))) C₃ h := by
  have h := P.here t P.time h' ⟨hh,hh'⟩
  rw [value_profile,value_profile] at h
  linarith only [h]

omit [Nonempty L] in
theorem strength_pos : 0 < h := by
  apply lt_of_le_of_ne P.strength.1
  rintro rfl
  have hp := P.prices S
  exact start_false hp.1 hp.2 (grade_pos (lower_pos σ a c)) S.penalty.le S.steep
    (by linarith [S.strength]) fun h' hh hh' => P.maximal hh hh'

omit [Nonempty L] in
/-- The first-order condition in the density. -/
theorem slope : clockSlope M W H a t (moment 1*h)-∫ y, clockSlope M W H c t (h*exp y) ∂soft =
    A*grade (lower σ a c)^4+(markCost d b+1)*(2*max 0 ((markCost d b+1)*t+κ₀-X₀)) := by
  have ho := S.order_all P.low P.start
  have h₁ : launch d b A k₁ < t := by linarith [P.late S,S.start_pos]
  have hd := value_deriv M W H σ (A := A) (δ := δ) (N := N₁) (C₃ := C₃) (markCost d b+1) X₀ κ₀ a c
    S.low S.kernel (T := T+1) ⟨P.time_pos S,by linarith [P.time.2]⟩ (S.small ho.1) (S.small ho.2)
    P.strength.1
  have hm : IsLocalMax (fun v => value M W H σ A δ N₁ C₃ (markCost d b+1) X₀ κ₀ a c v h) t := by
    filter_upwards [Icc_mem_nhds h₁ (P.early S)] with v hv
    exact P.here v hv h P.strength
  have h := hm.hasDerivAt_eq_zero hd
  linarith only [h]

omit [DecidableEq L] [Nonempty L] [Fintype J] [NeZero a] [NeZero c] P in
theorem rare_pos : 0 < rare d b k₁ N₁ := by
  have h₁ := column_nonneg S.low S.pos N₁
  have h₂ := S.pos
  have h₃ := S.low
  unfold rare markCost
  positivity

omit [DecidableEq L] [Nonempty L] [Fintype J] [NeZero a] [NeZero c] P in
theorem rare_spec : rare d b k₁ N₁*(b+1) ≤ 1/2 ∧ N₁*(rare d b k₁ N₁*b) ≤ 1/2 ∧
    k₁*(rare d b k₁ N₁*((2*b+1)^2+((b+1)^2+columnCap N₁ d b)+markCost d b^2)) ≤ 1/2 := by
  have h₁ := column_nonneg S.low S.pos N₁
  have h₂ := S.pos
  have h₃ := S.low
  let E := (2*b+1)^2+((b+1)^2+columnCap N₁ d b)+markCost d b^2
  have hE : 0 ≤ E := by unfold E markCost;positivity
  let Q := 2*k₁*E+2*N₁*b+2*(b+1)
  have g₁ : 0 ≤ 2*k₁*E := by positivity
  have g₂ : 0 ≤ 2*N₁*b := by positivity
  have hQ : 0 < Q := by unfold Q;positivity
  have hr : rare d b k₁ N₁ = 1/Q := rfl
  rw [hr]
  refine ⟨?_,?_,?_⟩
  · rw [one_div_mul_eq_div,div_le_iff₀ hQ]
    change b+1 ≤ 1/2*(2*k₁*E+2*N₁*b+2*(b+1))
    linarith only [g₁,g₂]
  · rw [one_div_mul_eq_div,← mul_div_assoc,div_le_iff₀ hQ]
    change N₁*b ≤ 1/2*(2*k₁*E+2*N₁*b+2*(b+1))
    linarith only [g₁,h₂]
  · rw [one_div_mul_eq_div,← mul_div_assoc,div_le_iff₀ hQ]
    change k₁*E ≤ 1/2*(2*k₁*E+2*N₁*b+2*(b+1))
    linarith only [g₂,h₂]

omit [Nonempty L] in
/-- The first-order condition in the side information. -/
theorem probe (hτ : 2*k₁*τ ≤ rare d b k₁ N₁) {g : L → ℝ} (hg : ReplicaMetric.Box d b g) :
    readout (clockLaw M W H a t (moment 1*h)) g-
      ∫ y, readout (clockLaw M W H c t (h*exp y)) g ∂soft ≤
    markCost d b*(2*max 0 ((markCost d b+1)*t+κ₀-X₀))+grade (lower σ a c)^8 := by
  have ho := S.order_all P.low P.start
  have hN := order_high (S.order₂.trans S.order₃) P.high P.stop
  have hb := S.pos
  have hd := S.low
  have hb₁ := S.one
  let s := rare d b k₁ N₁
  have hs : 0 < s := rare_pos S
  obtain ⟨r₁,r₂,r₃⟩ := rare_spec S
  have hs₁ : s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ b+1 by linarith only [hb]) hs.le
    change s*(b+1) ≤ 1/2 at r₁
    linarith only [this,r₁]
  have hs₂ : s*b ≤ 1 := by
    change s*(b+1) ≤ 1/2 at r₁
    linarith only [r₁,hs]
  have hn {n : ℕ} (hn : n ≤ N₁) : n*(s*b) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)).trans r₂
  have hm : Admissible d b s g := mark_admissible hd hg hs
    (r₁.trans (by linarith [S.half])) (r₁.trans (by linarith [S.two]))
  have sm := S.small_at ho.1 (P.time_pos S) P.time.2
  have sm' := S.small_at ho.2 (P.time_pos S) P.time.2
  have h₁ := mark_gain M W H a c hd S.kernel hb₁ hg hm sm sm' P.strength.1 (hn hN.1) (hn hN.2) hs₁ hs₂
  have hκ : 0 ≤ κ₀+markCost d b*s := by
    have := P.budget
    unfold markCost
    positivity
  have h₂ := P.near ⟨J × Bool,W.append (binarySide hm),κ₀+markCost d b*s,a,c⟩
    ⟨hκ,by
      have := append_moment W (binarySide hm) P.mom (mark_moment hm hb₁ hs₁)
      rwa [← exp_add] at this,P.low,P.high,P.start,P.stop⟩ t P.time h P.strength
  change value M (W.append (binarySide hm)) H σ A δ N₁ C₃ (markCost d b+1) X₀
    (κ₀+markCost d b*s) a c t h ≤ _ at h₂
  let x := (markCost d b+1)*t+κ₀-X₀
  have h₃ := bar_step x (y := markCost d b*s)
  have e₁ : x+markCost d b*s = (markCost d b+1)*t+(κ₀+markCost d b*s)-X₀ := by unfold x;ring
  rw [e₁] at h₃
  have h₄ := column_mono hd hb hN.2
  have h₅ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg s)
  have h₆ : 1/(k₁:ℝ) ≤ grade (lower σ a c)^8 := by
    rw [grade_eight]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (lower_pos σ a c)) (Nat.cast_le.mpr P.high)
  have hk : (0:ℝ) < k₁ := Nat.cast_pos.mpr (by have := S.two_le;have := S.order₁;omega)
  let Δ := readout (clockLaw M W H a t (moment 1*h)) g-
    ∫ y, readout (clockLaw M W H c t (h*exp y)) g ∂soft
  let E := (2*b+1)^2+((b+1)^2+columnCap N₁ d b)+markCost d b^2
  have h₇ : s*Δ ≤ s*(markCost d b*(2*max 0 x))+s*(s*E)+τ := by
    have hv : priceGraph M (W.append (binarySide hm)) H a t (moment 1*h)-
        avg (priceGraph M (W.append (binarySide hm)) H c t) h-
        (priceGraph M W H a t (moment 1*h)-avg (priceGraph M W H c t) h) ≤
        2*max 0 x*(markCost d b*s)+(markCost d b*s)^2+τ := by
      unfold value at h₂
      change _ ≤ bar x+_+_ at h₃
      change _ ≤ _-bar x+τ at h₂
      linarith only [h₂,h₃]
    have hv' := h₁.trans hv
    change s*Δ-_ ≤ _ at hv'
    unfold E
    linarith only [hv',h₅]
  have h₈ : s*(s*E) ≤ s*(1/(2*k₁)) := by
    apply mul_le_mul_of_nonneg_left _ hs.le
    rw [le_div_iff₀ (by positivity)]
    change k₁*(s*E) ≤ 1/2 at r₃
    linarith only [r₃]
  have h₉ : τ ≤ s*(1/(2*k₁)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    change 2*k₁*τ ≤ s at hτ
    linarith only [hτ]
  have h₀ : s*Δ ≤ s*(markCost d b*(2*max 0 x)+1/k₁) := by
    have e : s*(1/(2*k₁))+s*(1/(2*k₁)) = s*(1/(k₁:ℝ)) := by
      field_simp
      ring
    linarith only [h₇,h₈,h₉,e]
  have := le_of_mul_le_mul_left h₀ hs
  change Δ ≤ markCost d b*(2*max 0 x)+_
  linarith only [this,h₆]

omit [DecidableEq L] [Nonempty L] in
/-- The second price is not larger than the first. -/
theorem level : avg (priceGraph M W H c t) h ≤ priceGraph M W H a t (moment 1*h) := by
  have h₁ := P.pos
  have h₂ := reward_le S.penalty S.amp S.amp' (grade_pos (lower_pos σ a c)) P.strength.1
  have h₃ := bar_nonneg ((markCost d b+1)*t+κ₀-X₀)
  have h₄ := (P.signs S).2.2.1
  have hA := S.amp_pos
  have hq := grade_nonneg (lower σ a c)
  have ht := P.time_pos S
  have hC := S.penalty
  have h₅ : 0 ≤ A*grade (lower σ a c)^4*t := by positivity
  have h₆ : 0 ≤ A*grade (lower σ a c)^4 := by positivity
  have h₇ : 0 ≤ C₃*h^2 := by positivity
  unfold value at h₁
  rw [bonus_eq,fine] at h₁
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
end Peak
end Rate
end Visibility
