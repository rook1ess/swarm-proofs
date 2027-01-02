module

public import Astra.PairMoment

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (N : Signal X Y) (R : Signal X Z) (p : FiniteLaw X) {h A : ℝ}

def OverlapCap (A : ℝ) := ∃ a : Y → ℝ, (∀ y, a y ∈ Set.Icc 0 A) ∧
  ∀ x u, R.lrProduct x u ≤ Real.exp (N.weightedPair p a x u)

def momentCost (A h : ℝ) := (1+h^2)*(1+Real.exp ((A+1)*h^2)+1)*(A+1)^2

theorem momentCost_pos (ha : 0 ≤ A) (h : ℝ) : 0 < momentCost A h := by
  unfold momentCost
  positivity

theorem exp_weighted {a : Y → ℝ} (ha : ∀ y, a y ∈ Set.Icc 0 A)
    (hh : ∀ x y, N.lr x y ≤ h) :
    p.expect (fun x => p.expect (fun u => Real.exp (N.weightedPair p a x u))) ≤
    1+(1+Real.exp (A*h^2)+1)*(A^2*N.corr p) := by
  have he := p.expect_mono fun x => p.expect_mono fun u =>
    exp_capped (N.weighted_bound p a ha hh x u)
  simp only [expect_add,expect_const,expect_mul_left,weighted_mean,add_zero] at he
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (N.weighted_le p a ha) (by positivity)))

theorem overlap_moment (hh : ∀ x y, N.lr x y ≤ h) (hc : N.OverlapCap R p A) :
    R.chi p + N.displacement R p ≤ momentCost A h * N.corr p := by
  obtain ⟨a,ha,he⟩ := hc
  let H := 1+h^2
  have hH : 0 < H := by unfold H; positivity
  have h₁ : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
  let b y := a y+H⁻¹
  have hb y : b y ∈ Set.Icc 0 (A+1) :=
    ⟨add_nonneg (ha y).1 (inv_pos.mpr hH).le,add_le_add (ha y).2 (inv_le_one_of_one_le₀ h₁)⟩
  have hv x u : N.weightedPair p b x u =
      N.weightedPair p a x u + H⁻¹*N.pairing p p x u := by
    simp only [weightedPair,pairing,b,add_mul,expect_add,expect_mul_left]
  have ht x u : R.lrProduct x u*(H+N.pairing p p x u) ≤ H*Real.exp (N.weightedPair p b x u) := by
    have hn : 0 ≤ H+N.pairing p p x u := by
      unfold H; linarith [(abs_le.mp (N.pairing_bound p hh x u)).1]
    rw [hv,Real.exp_add,mul_left_comm]
    apply mul_le_mul (he x u) _ hn (Real.exp_pos _).le
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hH.le)
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hH.ne',one_mul,mul_one,add_comm]
  have hq := p.expect_mono fun x => p.expect_mono (ht x)
  rw [← moment_eq] at hq
  simp only [expect_mul_left] at hq
  have h₀ := hq.trans (mul_le_mul_of_nonneg_left (N.exp_weighted p hb hh) hH.le)
  have hu := le_mul_of_one_le_left (R.chi_nonneg p) h₁
  unfold momentCost
  unfold H at h₀ hu
  linarith only [h₀,hu]

end Astra.Signal
