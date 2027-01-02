module

public import Astra.ChargeCap

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw
variable {L : Type} [Fintype L] [Nontrivial L] (S : Sym L)
    {D : Evaluator L} {r a b c M : ℝ} {μ ν : Law L} {K : Law L → Law L}

omit [Nontrivial L] in
theorem TestedBound.on_gap (h : S.TestedBound (gapEval μ ν) a r) (hk : CommonInput K) :
    S.TestedBound (gapEval (K μ) (K ν)) a r :=
  fun x k f hf => (hk μ ν _ (S.weight_cont x hf.cont)).trans (h x k f hf)

def readFactor (M : ℝ) := Real.exp (M*S.upper-M)*(M*S.upper)

theorem readFactor_nonneg (ht : 0 ≤ M) : 0 ≤ S.readFactor M := by
  have := one_pos.trans_le S.upper_ge
  unfold readFactor; positivity

theorem read_stable [DecidableEq L] (ht : 0 ≤ M) (hk : CommonInput K)
    (h : S.TestedBound (gapEval μ ν) a S.testBase) :
    S.TestedBound (S.readGap M (K μ) (K ν)) (S.readFactor M*a) S.testBase := by
  have hx := TestedBound.raw S h
  have hi := S.read_contract ht hx.nonneg S.base_gt (TestedBound.on_gap S h hk)
  refine TestedBound.weaken S hi le_rfl
    (add_nonneg S.share_range.1.le (mul_nonneg (sub_nonneg.mpr S.share_range.2.le)
      (one_pos.trans S.base_gt).le)) ?_
  nlinarith [S.base_gt,S.share_range.1]

theorem tilt_initial (hd : Limited D) (hc : 1 ≤ c) (h : S.Improves D c b)
    (h₁ : b ≤ a) (h₂ : sizeAt S.testBase D ≤ a) (j : ℕ) :
    S.TestedBound D (c^j*(S.upper*(a*S.testBase))) (S.exponent j) := by
  have hp := (hd.size_nonneg S.base_gt.le).trans h₂
  have ht := le_mul_of_one_le_right hp S.base_gt.le
  have hh := le_mul_of_one_le_left (hp.trans ht) S.upper_ge
  induction j with
  | zero =>
    obtain ⟨N,hn⟩ := hd.2
    rw [pow_zero,one_mul,exponent,pow_zero,one_mul,add_sub_cancel]
    exact S.upgrade hd.1 hn S.base_gt.le (by norm_num) S.base_retry
      ((hd.attain S.base_gt.le).weaken h₂ (one_pos.trans S.base_gt).le le_rfl)
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact h j _ (h₁.trans (ht.trans (hh.trans (le_mul_of_one_le_left (hp.trans
      (ht.trans hh)) (one_le_pow₀ hc))))) ih

variable [DecidableEq L]

theorem tilt_pair (ht : 0 ≤ M) :
    ∃ (F : Finset (Direction L Bool)) (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ K, CommonInput K → ∀ μ ν,
    S.TestedBound (gapEval μ ν)
      (C*(S.readSize M K μ+S.readSize M K ν+B*S.testsTotal (gapEval μ ν) F)) S.testBase := by
  obtain ⟨F,B,hB,h⟩ := S.read_compression ht
  obtain ⟨j,hj⟩ := S.exponent_small
  have hc := S.improveCost_ge ht
  have := one_pos.trans_le hc
  have := one_pos.trans_le S.upper_ge
  have := one_pos.trans S.base_gt
  refine ⟨F,B,(S.improveCost M)^j*(S.upper*S.testBase),hB,by positivity,?_⟩
  intro K hK μ ν
  have hr := S.two_errors M K ht μ ν
  have hi := S.improves_read (limited_gap μ ν) ⟨ht,le_rfl⟩ (hK μ ν) hr
  have h₂ := (h _ (limited_gap μ ν) M ⟨ht,le_rfl⟩ _ _ (hK μ ν)).trans (add_le_add hr le_rfl)
  have h₁ := le_add_of_nonneg_right (mul_nonneg hB.le (S.total_pos (gapEval μ ν) F))
    (a := S.readSize M K μ+S.readSize M K ν)
  exact TestedBound.weaken S (S.tilt_initial (limited_gap μ ν) hc hi h₁ h₂ j)
    (by apply le_of_eq; ring) ((one_pos.trans S.floor_gt).trans_le (S.exponent_lower j)).le hj.le

end Astra.Sym
