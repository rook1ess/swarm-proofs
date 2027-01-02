module

public import Astra.SampleSize

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology

variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {D : Evaluator L} {C U : ℝ}

/-- One improvement of the growth rate for tests of increasing order. -/
def Improves (D : Evaluator L) (C U : ℝ) := ∀ (j : ℕ) (A : ℝ), U ≤ A →
    S.TestedBound D A (S.exponent j) → S.TestedBound D (C*A) (S.exponent (j+1))

theorem iterate_improvement (hd : Limited D) (hc : 1 ≤ C) (ht : S.Improves D C U)
    (hu : U ≤ sizeAt S.testBase D) (j : ℕ) :
    S.TestedBound D (C^j*(S.upper*(sizeAt S.testBase D*S.testBase))) (S.exponent j) := by
  have hp := hd.size_nonneg S.base_gt.le
  have hb := le_mul_of_one_le_right hp S.base_gt.le
  have hh := le_mul_of_one_le_left (hp.trans hb) S.upper_ge
  induction j with
  | zero =>
    obtain ⟨M,hm⟩ := hd.2
    rw [pow_zero,one_mul,exponent,pow_zero,one_mul,add_sub_cancel]
    exact S.upgrade hd.1 hm S.base_gt.le (by norm_num) S.base_retry (hd.attain S.base_gt.le)
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact ht j _ (hu.trans (hb.trans (hh.trans (le_mul_of_one_le_left (hp.trans
      (hb.trans hh)) (one_le_pow₀ hc))))) ih

theorem tail_rate (hc : 1 ≤ C) :
    ∃ K : ℕ, ∀ D : Evaluator L, Limited D → ∀ U : ℝ, S.Improves D C U →
      U ≤ sizeAt S.testBase D → ∀ k ≥ K, ∀ f, SampleTest k f →
      |D f| ≤ sizeAt S.testBase D/2*S.testBase^k := by
  obtain ⟨j,hj⟩ := S.exponent_small
  have hb := one_pos.trans S.base_gt
  have hr := (one_pos.trans S.floor_gt).trans_le (S.exponent_lower j)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hr hb).le ((div_lt_one hb).mpr hj)
  have h := hp.const_mul (C^j*S.upper*S.testBase)
  rw [mul_zero] at h
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h.eventually_le_const (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨K,fun D hd U ht hu k hk f hf => ?_⟩
  have h₁ := hK k hk
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hb _)] at h₁
  apply (TestedBound.raw S (S.iterate_improvement hd hc ht hu j) k f hf).trans
  have hz := mul_le_mul_of_nonneg_left h₁ (hd.size_nonneg S.base_gt.le)
  linarith only [hz]

theorem finite_order (hc : 1 ≤ C) :
    ∃ K : ℕ, ∀ D : Evaluator L, Limited D → ∀ U : ℝ, 0 ≤ U → S.Improves D C U →
      sizeAt S.testBase D ≤ U ∨
      ∃ k < K, ∃ f, SampleTest k f ∧ sizeAt S.testBase D/2 < |D f| := by
  obtain ⟨K,hK⟩ := S.tail_rate hc
  refine ⟨K,fun D hd U hU ht => ?_⟩
  by_cases hu : sizeAt S.testBase D ≤ U
  · exact Or.inl hu
  have hn := hd.size_nonneg S.base_gt.le
  right
  by_contra! he
  have hb : SampleBound D (sizeAt S.testBase D/2) S.testBase := by
    intro k f hf
    rcases lt_or_ge k K with h|h
    · exact (he _ h _ hf).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ S.base_gt.le))
    exact hK D hd U ht (le_of_not_ge hu) k h f hf
  linarith [hb.size_le]

end Astra.Sym
