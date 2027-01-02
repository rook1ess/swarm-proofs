module
public import Visibility.RateValue

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
A violation of the rate produces a contact. The penalized difference of the two
prices is almost maximized over the side information and the two sizes, and
exactly maximized over the density and the strength.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric MarkFlow Pin SBM Astra.Binary GraphKL Ordered Leaf Grow
universe u
variable {L : Type u} [Fintype L] [DecidableEq L] [Nonempty L]

section mark
variable (M : SBM L) {J : Type*} [Fintype J] {Z : Type u} [Fintype Z] (W : Side L J) (H : Side L Z)
  (a c : ℕ) [NeZero a] [NeZero c] {d b t h s : ℝ} {g : L → ℝ}

theorem column_mono (hd : 0 < d) (hb : 0 < b) {m n : ℕ} (h : m ≤ n) :
    columnCap m d b ≤ columnCap n d b := by
  have hW := width_pos hd hb
  have h₁ : 0 ≤ 2*b^2*width d b+b*probeCap b := by unfold probeCap;positivity
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h) h₁
  unfold columnCap
  linarith only [h₂]

theorem column_nonneg (hd : 0 < d) (hb : 0 < b) (n : ℕ) : 0 ≤ columnCap n d b := by
  have hW := width_pos hd hb
  unfold columnCap probeCap
  positivity

omit [Fintype L] [DecidableEq L] [Nonempty L] in
theorem integral_gap {F P Q : ℝ → ℝ} {s C : ℝ} (h₁ : Integrable F soft) (h₂ : Integrable Q soft)
    (h₃ : Integrable P soft) (h : ∀ y, Q y-P y ≤ s*F y+C) :
    (∫ y, Q y ∂soft)-(∫ y, P y ∂soft) ≤ s*(∫ y, F y ∂soft)+C := by
  have i : Integrable (fun _ : ℝ => C) soft := integrable_const C
  have hh := integral_mono (h₂.sub h₃) ((h₁.const_mul s).add i) h
  have e₁ : ∫ y, (Q y-P y) ∂soft = (∫ y, Q y ∂soft)-∫ y, P y ∂soft := integral_sub h₂ h₃
  have e₂ : ∫ y, (s*F y+C) ∂soft = s*(∫ y, F y ∂soft)+C := by
    rw [integral_add (h₁.const_mul s) i,integral_const_mul,integral_const,probReal_univ,one_smul]
  rw [← e₁,← e₂]
  exact hh

omit [Nonempty L] in
theorem readout_int (hd : 0 < d) (hb : 1 ≤ b) (hg : ReplicaMetric.Box d b g) (sm : Small (t/c) b)
    (hu : ∀ a i, M.kernel a i ≤ b) {φ : ℝ → ℝ} (hφ : Continuous φ) (hp : ∀ y, 0 ≤ φ y) :
    Integrable (fun y => readout (clockLaw M W H c t (φ y)) g) soft :=
  Spread.bounded_int (law_along M W H sm hu hφ hp (lam g)) (A := (2*b+1)^2) fun y => by
    have hr := readout_range hd hb hg (clockLaw M W H c t (φ y))
    change |readout _ g| ≤ _
    rw [abs_of_nonneg hr.1]
    exact hr.2

omit [Nonempty L] in
/-- A rare mark at every vertex changes the difference of the prices by the
difference of the two readouts. -/
theorem mark_gain (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hb : 1 ≤ b)
    (hg : ReplicaMetric.Box d b g) (hm : Admissible d b s g) (sm : Small (t/a) b)
    (sm' : Small (t/c) b) (hh : 0 ≤ h) (ha : a*(s*b) ≤ 1/2) (hc : c*(s*b) ≤ 1/2) (hs : s ≤ 1)
    (hs' : s*b ≤ 1) :
    s*(readout (clockLaw M W H a t (moment 1*h)) g-
      ∫ y, readout (clockLaw M W H c t (h*exp y)) g ∂soft)-
        s^2*((2*b+1)^2+((b+1)^2+columnCap c d b)) ≤
    priceGraph M (W.append (binarySide hm)) H a t (moment 1*h)-
      avg (priceGraph M (W.append (binarySide hm)) H c t) h-
      (priceGraph M W H a t (moment 1*h)-avg (priceGraph M W H c t) h) := by
  have hκ := moment_pos 1 (by norm_num)
  have hu (x i) := (hw x i).2
  have h₁ := (mark_price M W H hm hb sm hu (z := moment 1*h) (mul_nonneg hκ.le hh) ha hs hs').1
  have hz (y : ℝ) : 0 ≤ h*exp y := mul_nonneg hh (exp_pos y).le
  have i₁ : Integrable (fun y => readout (clockLaw M W H c t (h*exp y)) g) soft :=
    readout_int M W H c hd hb hg sm' hu (φ := fun y => h*exp y) (by fun_prop) hz
  have i₂ := (clock_price M (W.append (binarySide hm)) H sm' hu).value_int hh
  have i₃ := (clock_price M W H sm' hu).value_int hh
  have h₂ := integral_gap i₁ i₂ i₃ fun y => (mark_price M W H hm hb sm' hu (hz y) hc hs hs').2
  change avg (priceGraph M (W.append (binarySide hm)) H c t) h-avg (priceGraph M W H c t) h ≤ _ at h₂
  have e : ∀ x₁ x₂ x₃ x₄ r i E F : ℝ, s*r-s^2*E ≤ x₁-x₂ → x₃-x₄ ≤ s*i+s^2*F →
      s*(r-i)-s^2*(E+F) ≤ x₁-x₃-(x₂-x₄) := fun _ _ _ _ _ _ _ _ k₁ k₂ => by linarith only [k₁,k₂]
  exact e _ _ _ _ _ _ _ _ h₁ h₂
end mark

/-- Side information with its budget, and two sizes. -/
structure State (L : Type u) where
  J : Type
  [fin : Fintype J]
  W : Side L J
  κ₀ : ℝ
  a : ℕ
  c : ℕ
  [nea : NeZero a]
  [nec : NeZero c]

attribute [instance] State.fin State.nea State.nec

/-- The constants of one comparison. -/
structure Scheme (M : SBM L) {Z : Type u} [Fintype Z] (H : Side L Z)
    (d b D T h₁ C₃ A δ X₀ : ℝ) (k₀ k₁ N₀ N₁ : ℕ) : Prop where
  low : 0 < d
  half : d ≤ 1/2
  two : 2 ≤ b
  kernel : ∀ a i, M.kernel a i ∈ Set.Icc d b
  time : 0 < T
  strength : 0 < h₁
  penalty : 0 < C₃
  amp : 16 ≤ A
  amp' : 2048/C₃ ≤ A
  steep : 2*(markCap H*moment 1+C₃) < √A
  rate : 0 < δ
  late : 2*(T*coinCap d b) < bar ((markCost d b+1)*T-X₀)
  wide : ∀ κ₀, D < exp κ₀ → 2*(T*coinCap d b) < bar (κ₀-X₀)
  cap : 2*(T*coinCap d b) ≤ C₃/2*h₁^2
  sizes : ∀ n : ℕ, k₀ ≤ n+1 → 0 < n ∧ Small ((T+1)/n) b
  first : 2*(T*coinCap d b) < A*grade k₀^4/2
  last : 2*(T*coinCap d b)+rank δ N₁ N₀ ≤ 0
  order₁ : k₀ ≤ k₁
  order₂ : k₁ ≤ N₀
  order₃ : N₀ ≤ N₁

/-- The states over which the value is maximized. -/
def states (L : Type u) (σ : Bool) (k₀ k₁ N₀ N₁ : ℕ) : Set (State L) :=
  {p | 0 ≤ p.κ₀ ∧ MomentBound p.W (exp p.κ₀) ∧ k₀ ≤ lower σ p.a p.c ∧ lower σ p.a p.c ≤ k₁ ∧
    N₀ ≤ upper σ p.a p.c ∧ upper σ p.a p.c ≤ N₁}

theorem order_low {σ : Bool} {k N a c : ℕ} (hk : k ≤ N) (h₁ : k ≤ lower σ a c)
    (h₂ : N ≤ upper σ a c) : k ≤ a ∧ k ≤ c := by
  cases σ
  · exact ⟨hk.trans h₂,h₁⟩
  · exact ⟨h₁,hk.trans h₂⟩

theorem order_high {σ : Bool} {k N a c : ℕ} (hk : k ≤ N) (h₁ : lower σ a c ≤ k)
    (h₂ : upper σ a c ≤ N) : a ≤ N ∧ c ≤ N := by
  cases σ
  · exact ⟨h₂,h₁.trans hk⟩
  · exact ⟨h₁.trans hk,h₂⟩

theorem order_le {σ : Bool} {a c : ℕ} (h : lower σ a c ≤ upper σ a c) :
    lower σ a c ≤ a ∧ lower σ a c ≤ c := by
  cases σ
  · exact ⟨h,le_rfl⟩
  · exact ⟨le_rfl,h⟩

end Rate
end Visibility
