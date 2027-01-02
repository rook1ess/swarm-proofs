module

public import Astra.ChainLoss

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw MeasureTheory Supply
variable {L I : Type} [Fintype L] [Nontrivial L] [DecidableEq L] [Fintype I] (S : Sym L)
    {M t : ℝ} {A : Supply L} {n : ℕ} [NeZero n] {i j : ℕ}
    (h : Fits M t (A.noise n i)) (g : Fits M t (A.noise n j))

theorem tilt_noise (μ : Law L) :
    S.TestedBound (gapEval (raw h μ) (raw g μ))
      ((2*S.upper/M)* |(i:ℝ)*unitRate n-j*unitRate n|) S.testBase := by
  intro x k f hf
  let F := S.weightTest x f
  have hc := S.weight_cont x hf.cont
  have he : M*gapEval (raw h μ) (raw g μ) F =
      ((i:ℝ)*unitRate n-j*unitRate n)*
        (evalLaw (Chain.full L).val F-F (origin L)) := by
    rw [gapEval,mul_sub,raw_int _ _ hc,raw_int _ _ hc,noise_mass,noise_mass,
      noise_moment _ _ _ hc,noise_moment _ _ _ hc,evalLaw]
    ring
  have hb u : |F u| ≤ S.upper := by
    unfold F weightTest
    rw [abs_mul,abs_of_pos (S.link_pos _ _)]
    exact (mul_le_of_le_one_right (S.link_pos _ _).le (hf.bound _)).trans (S.link_upper _ _)
  have hd : |evalLaw (Chain.full L).val F-F (origin L)| ≤ 2*S.upper :=
    (abs_sub _ _).trans ((add_le_add (evalLaw_abs _ hb) (hb _)).trans_eq (two_mul _).symm)
  have hp := one_pos.trans_le S.upper_ge
  have := h.pos
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ S.base_gt.le))
  apply le_of_mul_le_mul_left _ h.pos
  have hE := congrArg abs he
  rw [abs_mul,abs_of_pos h.pos,abs_mul] at hE
  rw [weighted,← mul_assoc M,mul_div_cancel₀ _ h.pos.ne',mul_comm (2*S.upper)]
  exact hE.le.trans (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

def noiseLip (M : ℝ) := S.readFactor M * (2*S.upper/M)

theorem read_shift (μ : Law L) {e : ℝ}
    (he : S.TestedBound (S.readError M (raw h) μ) e S.testBase) :
    S.TestedBound (S.readError M (raw g) μ)
      (e+S.noiseLip M* |(i:ℝ)*unitRate n-j*unitRate n|) S.testBase := by
  have hi := S.tilt_noise h g μ
  have hl := S.read_contract h.pos.le (TestedBound.raw S hi).nonneg S.base_gt hi
  have hu := TestedBound.weaken S hl le_rfl (add_nonneg S.share_range.1.le
    (mul_nonneg (sub_nonneg.mpr S.share_range.2.le) (one_pos.trans S.base_gt).le))
    (show S.share+(1-S.share)*S.testBase ≤ S.testBase by nlinarith [S.share_range.1,S.base_gt])
  intro x k f hf
  rw [weighted,readError,add_mul,noiseLip,mul_assoc (S.readFactor _)]
  exact (abs_sub_le _ _ _).trans (add_le_add (he x k f hf) (hu x k f hf))

theorem chain_average (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ K, CommonInput K → ∀ {I : Type} [Fintype I]
      (p : FiniteLaw I) (m : I → Law L), IsOrderedLaw m →
      ∀ e : I → ℝ, (∀ i, S.TestedBound (S.readError M K (m i)) (e i) S.testBase) →
        S.TestedBound (S.readError M K (lawMean p m))
          (p.expect e + C*Real.sqrt (S.jensenLoss p m)) S.testBase := by
  obtain ⟨A,hA,h⟩ := S.chain_spread
  have hr := S.readFactor_nonneg hM
  refine ⟨S.readFactor M*Real.sqrt A+1,by positivity,?_⟩
  intro I₀ hk I _ p m ho e he
  obtain ⟨d,hd,hv⟩ := h p m ho
  have hm f (hf : Continuous f) : p.expect (fun i => evalLaw (m i) f) = evalLaw (lawMean p m) f :=
    (lawMean_int p m hf).symm
  have h₂ : p.expect (fun i => p.expect (d i)) ≤ Real.sqrt A*Real.sqrt (S.jensenLoss p m) := by
    apply (le_abs_self _).trans
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul hA.le]
    apply Real.sqrt_le_sqrt
    apply (p.sq_expect_le_expect_sq _).trans
    exact (p.expect_mono (fun i => p.sq_expect_le_expect_sq (d i))).trans hv
  intro x k f hf
  have hx := p.abs_expect_dom fun i => he i x k f hf
  have hg := p.abs_expect_dom fun i => S.read_stable hM hk (S.tilt_mean p m hm hd i) x k f hf
  simp only [weighted,readError,expect_sub,hm _ (S.weight_cont x hf.cont),expect_mul_right] at hx
  simp only [weighted,readGap,expect_sub,expect_const,expect_mul_right,expect_mul_left] at hg
  rw [weighted,readError,add_mul]
  apply (abs_sub_le _ _ _).trans (add_le_add hx (hg.trans ?_))
  have := one_pos.trans S.base_gt
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left h₂ hr).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))

end Astra.Sym
