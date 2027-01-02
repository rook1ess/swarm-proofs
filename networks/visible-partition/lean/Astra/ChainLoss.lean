module

public import Astra.OrderedSize

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L I : Type} [Fintype L] [Fintype I]

def IsOrderedLaw (m : I → Law L) := ∀ i j, Refines (m i) (m j) ∨ Refines (m j) (m i)

namespace Sym
variable [Nontrivial L] (S : Sym L) (p : FiniteLaw I) (m : I → Law L)

def jensenLoss := p.expect (fun i => S.Hamiltonian (m i)) - S.Hamiltonian (lawMean p m)

theorem jensen_nonneg (h : IsOrderedLaw m) : 0 ≤ S.jensenLoss p m :=
  sub_nonneg.mpr (S.ordered_jensen p m h)

omit [Nontrivial L] in
theorem pair_swap (μ ν : Law L) : S.pairRemainder μ ν = S.pairRemainder ν μ := by
  unfold pairRemainder; ring

theorem chain_test :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ μ ν : Law L,
      Refines μ ν ∨ Refines ν μ →
      S.TestedBound (gapEval μ ν) (B*|gapEval μ ν purity|) S.testBase ∧
      (B*|gapEval μ ν purity|)^2 ≤ C*S.pairRemainder μ ν := by
  obtain ⟨B,hB,hb⟩ := S.tilt_ordered
  obtain ⟨D,hD,hd⟩ := S.ordered_gap
  refine ⟨B,B^2*D,hB,by positivity,fun μ ν h => ?_⟩
  have he (α β : Law L) (h : Refines β α) :
      (B*|gapEval α β purity|)^2 ≤ B^2*D*S.pairRemainder α β := by
    rw [mul_pow,sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd β α h) (sq_nonneg _)
  rcases h with h|h
  · have hs (f : Msg L → ℝ) : |gapEval μ ν f| = |gapEval ν μ f| := abs_sub_comm _ _
    rw [hs,S.pair_swap]
    refine ⟨?_,he _ _ h⟩
    rw [abs_of_nonneg (purity_mono h)]
    intro x k f hf
    rw [weighted,hs]
    exact hb _ _ h x k f hf
  exact ⟨by rw [abs_of_nonneg (purity_mono h)]; exact hb _ _ h,he _ _ h⟩

theorem chain_spread :
    ∃ A : ℝ, 0 < A ∧ ∀ {I : Type} [Fintype I] (p : FiniteLaw I) (m : I → Law L),
    IsOrderedLaw m → ∃ d : I → I → ℝ,
      (∀ i j, S.TestedBound (gapEval (m i) (m j)) (d i j) S.testBase) ∧
      p.spread d ≤ A*S.jensenLoss p m := by
  obtain ⟨B,C,hB,hC,h⟩ := S.chain_test
  refine ⟨C*4,by positivity,?_⟩
  intro I _ p m hm
  refine ⟨fun i j => B*|gapEval (m i) (m j) purity|,fun i j => (h _ _ (hm i j)).1,?_⟩
  have he := p.expect_mono fun i => p.expect_mono fun j => (h _ _ (hm i j)).2
  simp only [expect_mul_left] at he
  rw [S.pair_average p m (μ := lawMean p m) (fun ν => (S.coupling_mix p m ν).symm),
    ← mul_assoc C] at he
  exact he

theorem chain_variance :
    ∃ A : ℝ, 0 < A ∧ ∀ {I : Type} [Fintype I] (p : FiniteLaw I) (m : I → Law L),
    IsOrderedLaw m → ∀ ρ : Law L,
      p.covariance (fun i => S.coupling (m i) ρ) (fun i => S.coupling (m i) ρ) ≤
        A*S.jensenLoss p m := by
  obtain ⟨A,hA,h⟩ := S.chain_spread
  have := S.energyCost_pos
  refine ⟨(2*S.energyCost)^2*A/2,by positivity,?_⟩
  intro I _ p m hm ρ
  obtain ⟨d,hd,he⟩ := h p m hm
  let f i := S.coupling (m i) ρ
  have hv i j : |f i-f j| ≤ 2*S.energyCost*d i j :=
    (S.probe_size_bound (m i) (m j) ρ).trans (mul_le_mul_of_nonneg_left
      (TestedBound.raw S (hd i j)).size_le (by positivity))
  have hh : p.spread (fun i j => |f i-f j|) ≤ p.spread (fun i j => 2*S.energyCost*d i j) :=
    p.expect_mono fun i => p.expect_mono fun j => pow_le_pow_left₀ (abs_nonneg _) (hv i j) 2
  rw [p.spread_abs,p.spread_scale] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  change p.covariance f f ≤ _
  linarith only [hu]

end Sym
end Astra
