module

public import Astra.ReadThreshold

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {M a b r e t : ℝ} {μ ν : Law L} {A : Supply L}

omit [DecidableEq L] in
theorem crossing :
    ∃ j : ℕ, (∀ i ≤ j, S.testBase ≤ S.exponent i) ∧ S.exponent (j+1) < S.testBase := by
  classical
  let m := Nat.find S.exponent_small
  have hm : S.exponent m < S.testBase := Nat.find_spec S.exponent_small
  have hp : m ≠ 0 := by
    intro h
    rw [h,exponent,pow_zero,one_mul,add_sub_cancel] at hm
    exact (not_lt_of_ge S.base_lt.le) hm
  refine ⟨m-1,fun i hi => le_of_not_gt (Nat.find_min S.exponent_small (show i < m by omega)),
    by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)]⟩

theorem read_tail (hM : 0 < M) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ r < S.testBase ∧
    ∀ {t : ℝ} {A : Supply L} (h : Fits M t A) {μ ν : Law L} {e a : ℝ},
      S.GapError M (raw h) μ ν e → e ≤ a → SampleBound (gapEval μ ν) a S.testBase →
      SampleBound (S.readGap M (raw h μ) (raw h ν)) (B*t*a) r := by
  obtain ⟨j,hj,hk⟩ := S.crossing
  have hp := one_pos.trans_le (S.rateCost_ge hM.le j)
  have hr : 0 < S.readFactor M := by
    have := one_pos.trans_le S.upper_ge
    unfold readFactor; positivity
  refine ⟨S.readFactor M/M*S.rateCost M j,S.exponent (j+1),by positivity,
    (one_pos.trans S.floor_gt).trans_le (S.exponent_lower _),hk,?_⟩
  intro t A h μ ν e a he hu ha
  have hd := S.up_to hM.le (raw_common h) he hu ha j hj
  have ht := S.base_gt.trans_le (hj _ le_rfl)
  have hv := TestedBound.raw S (S.step_gain h ht hd)
  exact hv.weaken (by apply le_of_eq;ring) (add_nonneg S.share_range.1.le
    (mul_nonneg (sub_nonneg.mpr S.share_range.2.le) (one_pos.trans ht).le)) (S.exponent_step j)

omit [DecidableEq L] in
theorem raw_sum_bound {h : Fits M t A} (he : S.GapError M (raw h) μ ν e)
    (hb : SampleBound (S.readGap M (raw h μ) (raw h ν)) b r) (k : ℕ)
    {f : Msg L → ℝ} (hf : SampleTest k f) :
    |gapEval μ ν f| ≤ e*S.testBase^k+b*r^k := by
  have hx := abs_sub_le (gapEval μ ν f) (S.readGap M (raw h μ) (raw h ν) f) 0
  rw [sub_zero,sub_zero] at hx
  exact hx.trans (add_le_add (TestedBound.raw S he k f hf) (hb k f hf))

end Astra.Sym
