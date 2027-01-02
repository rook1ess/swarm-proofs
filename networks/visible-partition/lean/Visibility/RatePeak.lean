module
public import Visibility.RateSelect

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! An almost maximal state, and what its maximality says. -/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]

/-- An almost maximal state at an exact maximum in the density and the strength. -/
structure Peak (M : SBM L) {Z : Type u} [Fintype Z] (H : Side L Z) (σ : Bool)
    (A δ C₃ B₀ X₀ t₁ T H₁ τ : ℝ) (k₀ k₁ N₀ N₁ : ℕ) {J : Type} [Fintype J] (W : Side L J)
    (κ₀ : ℝ) (a c : ℕ) [NeZero a] [NeZero c] (t h : ℝ) : Prop where
  budget : 0 ≤ κ₀
  mom : MomentBound W (exp κ₀)
  low : k₀ ≤ lower σ a c
  high : lower σ a c ≤ k₁
  start : N₀ ≤ upper σ a c
  stop : upper σ a c ≤ N₁
  time : t ∈ Set.Icc t₁ T
  strength : h ∈ Set.Icc 0 H₁
  pos : 0 < value M W H σ A δ N₁ C₃ B₀ X₀ κ₀ a c t h
  here : ∀ t' ∈ Set.Icc t₁ T, ∀ h' ∈ Set.Icc 0 H₁,
    value M W H σ A δ N₁ C₃ B₀ X₀ κ₀ a c t' h' ≤ value M W H σ A δ N₁ C₃ B₀ X₀ κ₀ a c t h
  near : ∀ p ∈ states L σ k₀ k₁ N₀ N₁, ∀ t' ∈ Set.Icc t₁ T, ∀ h' ∈ Set.Icc 0 H₁,
    value M p.W H σ A δ N₁ C₃ B₀ X₀ p.κ₀ p.a p.c t' h' ≤
      value M W H σ A δ N₁ C₃ B₀ X₀ κ₀ a c t h+τ

section
variable {M : SBM L} {Z : Type u} [Fintype Z] {H : Side L Z}
  {d b D T h₁ C₃ A δ X₀ τ : ℝ} {k₀ k₁ N₀ N₁ : ℕ} {σ : Bool}

/-- The smallest density of the comparison. -/
def launch (d b A : ℝ) (k : ℕ) := A*grade k^4/(8*coinCap d b)

namespace Scheme
variable (S : Scheme M H d b D T h₁ C₃ A δ X₀ k₀ k₁ N₀ N₁)
include S

omit [DecidableEq L] [Nonempty L] in
theorem pos : 0 < b := by linarith [S.two]
omit [DecidableEq L] [Nonempty L] in
theorem one : 1 ≤ b := by linarith [S.two]
omit [DecidableEq L] [Nonempty L] in
theorem order : d ≤ b := by linarith [S.two,S.half]
omit [DecidableEq L] [Nonempty L] in
theorem coin : 0 < coinCap d b := coinCap_pos S.low S.pos
omit [DecidableEq L] [Nonempty L] in
theorem amp_pos : 0 < A := by linarith [S.amp]

omit [DecidableEq L] [Nonempty L] in
theorem two_le : 2 ≤ k₀ := by
  by_contra h
  exact absurd (S.sizes 0 (by omega)).1 (lt_irrefl 0)

omit [DecidableEq L] [Nonempty L] in
theorem small {n : ℕ} (h : k₀ ≤ n) : Small ((T+1)/n) b := (S.sizes n (by omega)).2

omit [DecidableEq L] [Nonempty L] in
theorem small_at {n : ℕ} [NeZero n] (h : k₀ ≤ n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ T) :
    Small (t/n) b :=
  small_time (S.small h) ⟨ht,by linarith⟩

omit [DecidableEq L] [Nonempty L] in
theorem start_pos : 0 < launch d b A k₁ := by
  have h₁ := grade_pos (show 0 < k₁ by have := S.two_le;have := S.order₁;omega)
  have h₂ := S.amp_pos
  have h₃ := S.coin
  unfold launch
  positivity

omit [DecidableEq L] [Nonempty L] in
theorem order_all {a c : ℕ} (h₁ : k₀ ≤ lower σ a c) (h₂ : N₀ ≤ upper σ a c) : k₀ ≤ a ∧ k₀ ≤ c :=
  order_low (S.order₁.trans S.order₂) h₁ h₂

omit [Nonempty L] in
/-- The upper bound of the value at every admissible state. -/
theorem upper_bound {J : Type} [Fintype J] (W : Side L J) (κ₀ : ℝ) {a c : ℕ} [NeZero a] [NeZero c]
    (h₁ : k₀ ≤ lower σ a c) (h₂ : N₀ ≤ upper σ a c) (h₃ : lower σ a c ≤ k₁) {t h : ℝ}
    (ht : 0 < t) (ht' : t ≤ T) (hh : 0 ≤ h) :
    value M W H σ A δ N₁ C₃ (markCost d b+1) X₀ κ₀ a c t h ≤
      2*(t*coinCap d b)-A*grade k₁^4/2-C₃/2*h^2-bar ((markCost d b+1)*t+κ₀-X₀)+
        rank δ N₁ (upper σ a c) := by
  have ho := S.order_all h₁ h₂
  have h := value_upper M W H σ (δ := δ) (N := N₁) (markCost d b+1) X₀ κ₀ a c S.low S.kernel
    (S.small_at ho.1 ht ht') (S.small_at ho.2 ht ht') ht.le hh S.penalty S.amp S.amp'
  have hq : grade k₁^4 ≤ grade (lower σ a c)^4 :=
    pow_le_pow_left₀ (grade_nonneg _) (grade_anti (lower_pos σ a c) h₃) 4
  have := mul_le_mul_of_nonneg_left hq S.amp_pos.le
  linarith only [h,this]

omit [DecidableEq L] [Nonempty L] in
theorem lift_time {t : ℝ} (ht : 0 < 2*(t*coinCap d b)-A*grade k₁^4/2) : 2*launch d b A k₁ < t := by
  have h := S.coin
  unfold launch
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [ht]

omit [Nonempty L] in
/-- Almost maximal states exist as soon as one value is positive. -/
theorem exists_peak {s : ℝ} (hs : s ∈ Set.Ioc 0 T) {a₀ c₀ : ℕ} [NeZero a₀] [NeZero c₀]
    (hl : lower σ a₀ c₀ = k₁) (hu : upper σ a₀ c₀ = N₁)
    (hbase : 0 < value M (Side.empty L) H σ A δ N₁ C₃ (markCost d b+1) X₀ 0 a₀ c₀ s 0)
    (hτ : 0 < τ) (hτ' : τ < value M (Side.empty L) H σ A δ N₁ C₃ (markCost d b+1) X₀ 0 a₀ c₀ s 0) :
    ∃ (J : Type) (_ : Fintype J) (W : Side L J) (κ₀ : ℝ) (a c : ℕ) (_ : NeZero a) (_ : NeZero c)
      (t h : ℝ), Peak M H σ A δ C₃ (markCost d b+1) X₀ (launch d b A k₁) T (2*h₁) τ k₀ k₁ N₀ N₁
        W κ₀ a c t h := by
  let B₀ := markCost d b+1
  let f : State L → ℝ × ℝ → ℝ := fun p x => value M p.W H σ A δ N₁ C₃ B₀ X₀ p.κ₀ p.a p.c x.1 x.2
  let K := Set.Icc (launch d b A k₁) T ×ˢ Set.Icc 0 (2*h₁)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have ht₁ := S.start_pos
  have hc : ∀ p ∈ states L σ k₀ k₁ N₀ N₁, ContinuousOn (f p) K := by
    rintro p ⟨_,_,h₁,_,h₂,_⟩
    have ho := S.order_all h₁ h₂
    exact value_cont M p.W H σ B₀ X₀ p.κ₀ p.a p.c S.low S.kernel ht₁ (lt_add_one T)
      (S.small ho.1) (S.small ho.2) _
  have hB : ∀ p ∈ states L σ k₀ k₁ N₀ N₁, ∀ x ∈ K, f p x ≤ 2*(T*coinCap d b) := by
    rintro p ⟨_,_,h₁,h₃,h₂,h₄⟩ x ⟨hx,hy⟩
    have h := S.upper_bound p.W p.κ₀ h₁ h₂ h₃ (ht₁.trans_le hx.1) hx.2 hy.1
    have g₁ := mul_le_mul_of_nonneg_right hx.2 S.coin.le
    have g₂ := rank_nonpos S.rate.le h₄
    have g₃ := bar_nonneg (B₀*x.1+p.κ₀-X₀)
    have g₄ : 0 ≤ C₃/2*x.2^2 := by have := S.penalty;positivity
    have g₅ : 0 ≤ A*grade k₁^4/2 := by
      have := S.amp_pos
      have := grade_nonneg k₁
      positivity
    linarith only [h,g₁,g₂,g₃,g₄,g₅]
  let p₀ : State L := ⟨Unit,Side.empty L,0,a₀,c₀⟩
  have hp₀ : p₀ ∈ states L σ k₀ k₁ N₀ N₁ := by
    refine ⟨le_rfl,?_,S.order₁.trans_eq hl.symm,hl.le,S.order₃.trans_eq hu.symm,hu.le⟩
    change MomentBound (Side.empty L) (exp 0)
    have h := bounded_moments (H := Side.empty L) (B := 0) (fun a y => by
      have := Side.empty_weight (L := L)
      simp [Side.direct,Side.empty,FiniteLaw.uniform])
    rwa [mul_zero] at h
  have hx₀ : (s,(0:ℝ)) ∈ K := by
    have h := S.upper_bound (Side.empty L) 0 (σ := σ) (a := a₀) (c := c₀) (hp₀.2.2.1)
      hp₀.2.2.2.2.1 hl.le hs.1 hs.2 (le_refl 0)
    have g₂ := rank_nonpos S.rate.le hu.le
    have g₃ := bar_nonneg (B₀*s+0-X₀)
    have g₄ := S.lift_time (t := s) (by
      change _ ≤ _-_-_-bar (B₀*s+0-X₀)+_ at h
      linarith only [h,g₂,g₃,hbase])
    refine ⟨⟨?_,hs.2⟩,le_rfl,?_⟩
    · linarith only [g₄,ht₁]
    · have := S.strength
      change (0:ℝ) ≤ 2*h₁
      linarith only [this]
  obtain ⟨p,hp,x,hx,h₁,h₂⟩ := near_max hK hc hB hτ hp₀ hx₀
  have hpos : 0 < f p x := by
    have h := h₂ p₀ hp₀ _ hx₀
    have h' : τ < f p₀ (s,0) := hτ'
    linarith only [h,h']
  exact ⟨p.J,p.fin,p.W,p.κ₀,p.a,p.c,p.nea,p.nec,x.1,x.2,
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2,hx.1,hx.2,hpos,
      fun t' ht' h' hh' => h₁ (t',h') ⟨ht',hh'⟩,
      fun q hq t' ht' h' hh' => h₂ q hq (t',h') ⟨ht',hh'⟩⟩⟩
end Scheme
end
end Rate
end Visibility
