module

public import Astra.TiltGap

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw MeasureTheory

variable {L I : Type} [Fintype L] [Nontrivial L] [Fintype I] (S : Sym L)
    {M : ℝ} {K : Law L → Law L} (p : FiniteLaw I) (m : I → Law L)
    {μ : Law L} (hm : ∀ f, Continuous f → p.expect (fun i => evalLaw (m i) f) = evalLaw μ f)
    {d : I → I → ℝ} (hd : ∀ i j, S.TestedBound (gapEval (m i) (m j)) (d i j) S.testBase)

omit [Nontrivial L] in
include hd hm in
theorem tilt_mean (i : I) :
    S.TestedBound (gapEval (m i) μ) (p.expect (d i)) S.testBase := by
  intro x k f hf
  have hh := p.abs_expect_dom fun j => hd i j x k f hf
  unfold weighted gapEval at *
  rw [expect_sub,expect_const,expect_mul_right] at hh
  have hv := hm _ (S.weight_cont x hf.cont)
  unfold evalLaw at hv
  rwa [hv] at hh

theorem tilt_error (ht : 0 ≤ M) (K : Law L → Law L) (μ : Law L) :
    S.TestedBound (S.readError M K μ) (S.upper*(S.readSize M K μ*S.residualRate)) S.testBase := by
  have hl := S.error_limited M K ht μ
  obtain ⟨N,hN⟩ := hl.2
  exact TestedBound.weaken S (S.upgrade hl.1 hN S.residual_gt.le S.floor_gt.le
    S.residual_retry (hl.attain S.residual_gt.le)) le_rfl (one_pos.trans S.floor_gt).le S.floor_lt.le

include hm hd in
theorem tilt_average [DecidableEq L] (ht : 0 ≤ M) (hk : CommonInput K) :
    S.TestedBound (S.readError M K μ)
      (S.upper*(p.expect (fun i => S.readSize M K (m i))*S.residualRate)+
        S.readFactor M*p.expect (fun i => p.expect (d i))) S.testBase := by
  intro x k f hf
  let g := S.weightTest x f
  have hh := p.abs_expect_dom fun i => S.tilt_error ht K (m i) x k f hf
  have he := p.abs_expect_dom fun i =>
    S.read_stable ht hk (S.tilt_mean p m hm hd i) x k f hf
  simp only [weighted,readError,expect_sub,hm _ (S.weight_cont x hf.cont),
    expect_mul_right,expect_mul_left] at hh
  simp only [weighted,readGap,expect_sub,expect_const,expect_mul_right,expect_mul_left] at he
  rw [weighted,readError,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hh he)

omit [Nontrivial L] in
theorem tilt_pair_spread {V B C : ℝ} (F : Finset (Direction L Bool)) {r : I → ℝ}
    (hr : p.expect (fun i => r i^2) ≤ V)
    (hc : ∀ a, fluctuation p m (fun u => u.val a) ≤ V)
    (hp : ∀ R ∈ F, fluctuation p m (S.probe R.law) ≤ V) :
    p.spread (fun i j => C*(r i+r j+B*S.testsTotal (gapEval (m i) (m j)) F)) ≤
      C^2*(2*(4+B^2*testCount F))*V := by
  let G i j := S.testsTotal (gapEval (m i) (m j)) F
  rw [p.spread_scale]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  apply (p.spread_add (fun i j => r i+r j)
    (fun i j => B*G i j)).trans
  rw [p.spread_scale]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    ((p.spread_noise r).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
    (mul_le_mul_of_nonneg_left (S.total_spread p m F hc hp) (sq_nonneg B))) (by norm_num :
      (0:ℝ) ≤ 2)).trans_eq
  ring

end Astra.Sym
