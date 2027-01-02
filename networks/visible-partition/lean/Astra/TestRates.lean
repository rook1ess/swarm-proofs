module

public import Astra.ReweightBound

@[expose] public section
noncomputable section
namespace Astra
open Filter Topology

variable {L : Type} [Fintype L] {D : Evaluator L} {r b A B : ℝ}

theorem SampleBound.weaken (h : SampleBound D A b) (ha : A ≤ B) (hb : 0 ≤ b) (hr : b ≤ r) :
    SampleBound D B r := by
  intro k f hf
  exact (h k f hf).trans (mul_le_mul ha (pow_le_pow_left₀ hb hr _)
    (pow_nonneg hb _) (h.nonneg.trans ha))

namespace Sym
variable [Nontrivial L] (S : Sym L)

def testBase := 1+S.share/4
def testFloor := 1+S.share/8
def residualRate := 1+S.share^2/32

theorem base_gt : 1 < S.testBase := by unfold testBase; linarith [S.share_range.1]
theorem floor_gt : 1 < S.testFloor := by unfold testFloor; linarith [S.share_range.1]
theorem residual_gt : 1 < S.residualRate := by
  unfold residualRate
  have := S.share_range.1
  exact lt_add_of_pos_right _ (by positivity)
theorem floor_lt : S.testFloor < S.testBase := by
  unfold testBase testFloor; linarith [S.share_range.1]
theorem base_lt : S.testBase < 2 := by unfold testBase; linarith [S.share_range.2]
theorem base_energy : (1-S.share)*S.testBase^2 < 1 := by
  unfold testBase
  nlinarith [S.share_range.1,pow_pos S.share_range.1 3]
theorem base_retry : retryFactor S.share S.testBase 2 < 1 := by
  unfold retryFactor testBase
  nlinarith [S.share_range.1]
theorem residual_retry : retryFactor S.share S.residualRate S.testFloor < 1 := by
  rw [retryFactor,div_lt_iff₀ (one_pos.trans S.floor_gt)]
  unfold testFloor residualRate
  have hi := S.share_range.1
  have ht := S.share_range.2
  nlinarith only [pow_pos hi 2, pow_pos hi 4, mul_lt_mul_of_pos_left ht (pow_pos hi 2)]

def exponent (j : ℕ) := S.testFloor+(1-S.share)^j*(2-S.testFloor)

theorem exponent_lower (j : ℕ) : S.testFloor ≤ S.exponent j := by
  unfold exponent
  have := sub_pos.mpr S.share_range.2
  have := sub_pos.mpr (S.floor_lt.trans S.base_lt)
  exact le_add_of_nonneg_right (by positivity)

theorem exponent_step (j : ℕ) :
    S.share+(1-S.share)*S.exponent j ≤ S.exponent (j+1) := by
  unfold exponent
  rw [pow_succ]
  nlinarith only [mul_nonneg S.share_range.1.le (sub_nonneg.mpr S.floor_gt.le)]

theorem exponent_small : ∃ j, S.exponent j < S.testBase := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr S.share_range.2.le)
    (show 1-S.share < 1 by linarith [S.share_range.1])
  have he : Tendsto S.exponent atTop (𝓝 S.testFloor) := by
    simpa only [exponent,zero_mul,add_zero] using!
      (ht.mul_const (2-S.testFloor)).const_add S.testFloor
  exact (he.eventually (gt_mem_nhds S.floor_lt)).exists

omit [Nontrivial L] in
theorem TestedBound.weaken (h : S.TestedBound D A b) (ha : A ≤ B) (hb : 0 ≤ b) (hr : b ≤ r) :
    S.TestedBound D B r := fun x => (h x).weaken ha hb hr

end Sym
end Astra
