module

public import Astra.Update

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type*} [Fintype L] [Nonempty L] {t M : ℝ} {μ ν : Law L}

/-- The difference in total rates consists of uninformative messages. -/
def Dilution (t M : ℝ) (μ ν : Law L) :=
  ∀ f : Msg L → ℝ, Continuous f →
    M*(∫ u, f u ∂ν.toMeasure) = t*(∫ u, f u ∂μ.toMeasure) + (M-t)*f (origin L)

namespace Sym
variable (S : Sym L)

theorem response_zero (μ : Law L) (f : C(Msg L,ℝ)) :
    S.response μ f 0 = f (origin L) := by
  have he (z : Children L 0) : S.tested f z = f (origin L) := by
    have hz : z = fun _ => origin L := Subsingleton.elim _ _
    rw [hz,tested,norm_origin,root_origin,one_mul]
  rw [response]
  simp only [he,integral_const,probReal_univ,one_smul]

theorem diluted_test (hd : Dilution t M μ ν) (a : ℝ) (f : C(Msg L,ℝ)) :
    M • S.iterateTest a ν f = t • S.iterateTest a μ f + (M-t) • f := by
  ext x
  have h₁ : M * S.probe ν x = t * S.probe μ x := by
    have h := hd _ (S.log_link_cont x)
    simpa only [link_origin,show Λ 1 = 0 by simp [Λ],mul_zero,add_zero] using! h
  have h₂ : M * S.transfer ν f x = t * S.transfer μ f x + (M-t)*f x := by
    have h := hd _ (S.advanceTest_right f x)
    rw [show S.advanceTest f x (origin L) = f x by rw [advanceTest,revise_trivial,link_origin,one_mul]] at h
    exact h
  simp only [iterateTest,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,one_mul,ContinuousMap.coe_mk]
  linarith [congrArg (fun z => a*z) h₁]

theorem response_scale (d : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) (k : ℕ) :
    S.response μ (d • f) k = d * S.response μ f k := by
  simpa only [zero_smul,add_zero,zero_mul] using S.response_linear μ f f d 0 k

theorem payoff_dilute (hd : Dilution t M μ ν) (hn : Centered ν)
    (a : ℝ) (f : C(Msg L,ℝ)) (k : ℕ) :
    M*S.payoff a ν f (k+1) = t*S.payoff a ν (S.iterateTest a μ f) k + (M-t)*S.payoff a ν f k := by
  rw [payoff_succ _ _ hn,payoff,payoff,payoff,mul_add,← S.response_scale,S.diluted_test hd,
    response_linear]
  ring

theorem payoff_sum (ht : 0 ≤ t) (hm : Centered μ) (a : ℝ) (f : C(Msg L,ℝ)) :
    HasSum (fun k => pois t k * S.payoff a μ f k)
      (a*S.ψ t μ + ∫ u, f u ∂S.BP t μ) := by
  convert ((S.site_sum ht hm).mul_left a).add (S.test_series ht hm f.continuous) using 1
  funext k
  simp only [payoff,response]
  ring

theorem delete_idle (ht : 0 ≤ t) (hM : 0 ≤ M) (hm : Centered μ) (hn : Centered ν)
    (hd : Dilution t M μ ν) :
    S.ψ t μ = S.ψ M ν ∧ S.BP t μ = S.BP M ν := by
  have he (a : ℝ) (f : C(Msg L,ℝ)) :
      a*S.ψ t μ + (∫ u, f u ∂S.BP t μ) = a*S.ψ M ν + ∫ u, f u ∂S.BP M ν := by
    refine poisson_split t M (S.payoff a μ) (S.payoff a ν) (S.iterateTest a μ)
      (fun g => ?_) (S.payoff_succ a hm) (S.payoff_dilute hd hn a) f
      (S.payoff_sum ht hm a f) (S.payoff_sum hM hn a f)
    simp only [payoff,site_zero,response_zero]
  have : IsProbabilityMeasure (S.BP t μ) := S.bp_prob ht hm
  have : IsProbabilityMeasure (S.BP M ν) := S.bp_prob hM hn
  constructor
  · simpa using he 1 0
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  simpa only [zero_mul,zero_add] using! he 0 ⟨g,g.continuous⟩

end Sym
end Astra
