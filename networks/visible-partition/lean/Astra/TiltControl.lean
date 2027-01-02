module

public import Astra.MeanTilt

@[expose] public section
noncomputable section
namespace Astra.Sym
open FiniteLaw MeasureTheory
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {M : ℝ}

theorem tilt_control (ht : 0 ≤ M) :
    ∃ (F : Finset (Direction L Bool)) (A : ℝ), 0 < A ∧
    ∀ K, CommonInput K → ∀ {I : Type} [Fintype I] (p : FiniteLaw I) (m : I → Law L)
      (μ : Law L), (∀ f, Continuous f → p.expect (fun i => evalLaw (m i) f) = evalLaw μ f) →
      ∀ V : ℝ, 0 ≤ V →
      p.expect (fun i => S.readSize M K (m i)^2) ≤ V →
      (∀ a, fluctuation p m (fun u => u.val a) ≤ V) →
      (∀ R ∈ F, fluctuation p m (S.probe R.law) ≤ V) →
      S.TestedBound (S.readError M K μ) (A*Real.sqrt V) S.testBase := by
  obtain ⟨F,B,C,hB,hC,h⟩ := S.tilt_pair ht
  let D := C^2*(2*(4+B^2*testCount F))
  have hh := one_pos.trans_le S.upper_ge
  have hr := one_pos.trans S.residual_gt
  have hp := S.readFactor_nonneg ht
  have hd : 0 ≤ D := by unfold D testCount; positivity
  refine ⟨F,S.upper*S.residualRate+S.readFactor M*Real.sqrt D,by positivity,?_⟩
  intro K hk I _ p m μ hm V hv he hc ha
  let r i := S.readSize M K (m i)
  let d i j := C*(r i+r j+B*S.testsTotal (gapEval (m i) (m j)) F)
  have hd' (i j) : S.TestedBound (gapEval (m i) (m j)) (d i j) S.testBase :=
    h K hk _ _
  have h₁ : p.expect r ≤ Real.sqrt V := by
    apply (le_abs_self _).trans
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((p.sq_expect_le_expect_sq r).trans he)
  have h₂ : p.expect (fun i => p.expect (d i)) ≤ Real.sqrt D*Real.sqrt V := by
    apply (le_abs_self _).trans
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul hd]
    apply Real.sqrt_le_sqrt
    apply (p.sq_expect_le_expect_sq _).trans
    exact (p.expect_mono (fun i => p.sq_expect_le_expect_sq (d i))).trans
      (S.tilt_pair_spread p m F he hc ha)
  apply TestedBound.weaken S (S.tilt_average p m hm hd' ht hk) _ (one_pos.trans S.base_gt).le le_rfl
  apply (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hr.le) hh.le)
    (mul_le_mul_of_nonneg_left h₂ hp)).trans_eq
  ring

theorem tilt_graph (ht : 0 ≤ M) :
    ∃ (F : Finset (Direction L Bool)) (A : ℝ), 0 < A ∧
    ∀ K, CommonInput K → ∀ {n : ℕ} [NeZero n] {Y : Type} [Fintype Y]
      (B : Signal (Labels n L) Y) (V : ℝ), 0 ≤ V →
      (∀ R ∈ F, B.incrementVar (R.mark S n) (S.model.iid n) ≤ V) →
      S.TestedBound (S.readError M K (avgBelief (S.model.iid n) B.send))
        (A*Real.sqrt (1/n + S.errorMoment B M K + V)) S.testBase := by
  obtain ⟨F,A,hA,h⟩ := S.tilt_control ht
  refine ⟨F,A,hA,?_⟩
  intro K hk n _ Y _ B V hv hh
  have he : 0 ≤ S.errorMoment B M K := after_nonneg _ _ fun _ => sq_nonneg _
  have hn : 0 ≤ 1/(n:ℝ) := by positivity
  let p := S.model.iid n
  apply h K hk (p.output B.send) (fun y => empirical (p.posterior B.send y)) _
    (fun f _ => (avgBelief_int p B.send f).symm) _ (by positivity)
  · exact (le_add_of_nonneg_left hn).trans (le_add_of_nonneg_right hv)
  · intro a
    exact (S.model.first_variance B.send a).trans (by linarith)
  · intro R hR
    rw [S.probe_variance]
    exact (hh R hR).trans (by linarith)

end Astra.Sym
