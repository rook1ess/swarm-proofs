module

public import Astra.Supports

@[expose] public section
noncomputable section
namespace Astra.Comp
open Filter Binary
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L]
  {S : Sym L} {n m : ℕ} [NeZero n] [NeZero m] {R T C σ δ : ℝ}

def varCap (S : Sym L) (R : ℝ) := (R+7)*(2*S.width)^2
def shiftCap (S : Sym L) (R : ℝ) := (R+7)*(2*S.width)

theorem stable (x : State S n) (hx : x.mass ≤ R) {j : ℕ} (hj : j ≤ 7*n) :
    (S.padded x.signal j).Stable (n*varCap S R) (shiftCap S R) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hj' : (j:ℝ) ≤ 7*n := by exact_mod_cast hj
  have hh : (x.supply.noise n j).mass ≤ R+7 := by
    rw [Supply.noise_mass]
    apply add_le_add hx
    rw [unitRate,← mul_div_assoc,mul_one,div_le_iff₀ hn]; exact hj'
  have hw := S.width_pos
  apply Signal.stable_mono (x.valid.padded j).stable
  · rw [varCap,← mul_assoc]; gcongr
  · unfold shiftCap; gcongr

/-- Properties required at the current graph size by the two comparison directions. -/
structure Ready (S : Sym L) (n : ℕ) [NeZero n] (R T C σ δ : ℝ) : Prop where
  regular : S.regular n T
  sub : ∀ a : Side, ∀ x : State S n, x.mass ≤ R → ∀ t ∈ Set.Ioc 0 T,
    ∀ j : ℕ, 0 < j → j ≤ 6*n → ∀ w b : ℕ → ℝ, Steps w b →
      (∀ i k : ℕ, b (i+k)-b i ≤ k*(C/n)) →
      (∀ i, n*a.raw x t i - w i ≤ n*a.raw x t j - w j + C/n) →
      a.Upper x t j δ
  sup : ∀ a : Side, ∀ x : State S n, x.mass ≤ R → ∀ t ∈ Set.Ioc 0 T,
    ∀ j : ℕ, j ≤ 6*n → ∀ m : ℕ, [NeZero m] → σ*n ≤ m → m ≤ n →
      S.markBound/m ≤ δ → a.Lower m x t j δ

theorem ready_eventually (S : Sym L) (T : ℝ) (hR : 0 ≤ R)
    (hC : 0 < C) (hs : 0 < σ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Ready S n R T C σ δ := by
  have hr : ∀ᶠ n : ℕ in atTop, S.regular n T :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hr,S.contact_consistency.{0} (varCap S R) (shiftCap S R) T C hC hd,
    S.smooth_consistency.{0} (varCap S R) (shiftCap S R) T hs hd] with n hn h₁ h₂
  intro nn
  have hw := S.width_pos
  have hh : shiftCap S R ∈ Set.Icc 0 (shiftCap S R) := ⟨by unfold shiftCap; positivity,le_rfl⟩
  constructor
  · exact hn
  · intro a x hx t ht j hj hu w b hb hl ha
    have hsm := S.small ht.1 (S.regular_down hn ht.2)
    cases a with
    | field => exact Side.analytic_upper x j ht.1 hd
    | graph =>
      apply Side.graph_upper x j hsm hd
      exact (abs_le.mp (h₁ x.signal hsm hj le_rfl hh ⟨ht.1.le,ht.2⟩
        (stable x hx (by omega)) w b hb hl ha)).2
  · intro a x hx t ht j hj m mm hm hmn hb
    have hsm := S.small ht.1 (S.regular_down hn ht.2)
    cases a with
    | field => exact Side.analytic_lower x j ht.1 hd hb
    | graph =>
      exact Side.graph_lower x j hsm hd (h₂ x.signal hsm hm le_rfl hh ⟨ht.1.le,ht.2⟩
        (fun i => stable x hx (by omega)))

end Astra.Comp
