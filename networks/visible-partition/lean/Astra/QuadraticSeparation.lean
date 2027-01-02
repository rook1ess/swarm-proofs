module

public import Astra.PriceSteps

@[expose] public section
noncomputable section
namespace Astra
open Supply

theorem quadratic_payment {ε L C z w d : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hd : 0 ≤ d) (_hw : 0 ≤ w) (hz : 0 ≤ z)
    (h : 0 < z → w ≤ z/4 → ε*z^2 ≤ L*(2*d+C*(w*z))) :
    z^2 ≤ (16+(4*ε*L+(L*C)^2)/ε^2)*(d+w^2) := by
  have hv : 0 ≤ (4*ε*L+(L*C)^2)/ε^2 := by positivity
  rw [add_mul]
  rcases le_total z (4*w) with he|he
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hv
      (add_nonneg hd (sq_nonneg w))))
    nlinarith [pow_le_pow_left₀ hz he 2]
  apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ 16*(d+w^2)))
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hε)]
  rcases hz.eq_or_lt with ht|ht
  · rw [← ht,zero_pow (by decide : 2 ≠ 0),zero_mul]; positivity
  have hl := mul_le_mul_of_nonneg_left (h ht (by linarith)) hε.le
  have ha := sq_nonneg (ε*z-L*C*w)
  linarith only [hl,ha,mul_nonneg (sq_nonneg (L*C)) hd,
    mul_nonneg (mul_pos hε hL).le (sq_nonneg w)]

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {M : ℝ}

theorem quadratic_separation (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {A : Supply L} (h : Fits M t A)
      {μ ν : Law L} {a b δ : ℝ}, Centered μ → Centered ν →
      S.TestedBound (S.readError M (raw h) μ) a S.testBase →
      S.TestedBound (S.readError M (raw h) ν) b S.testBase →
      (∀ ρ : Law L, Centered ρ → S.coupling ν ρ-S.coupling μ ρ ≤ δ) →
      sizeAt S.testBase (gapEval μ ν)^2 ≤ C*(S.Hamiltonian μ-S.Hamiltonian ν+δ+(a+b)^2) := by
  obtain ⟨J,ε,c,hε,hc,hr⟩ := S.read_detection hM
  let L₀ := (1+1/(Real.exp (-M)*c))^J
  have hL : 0 < L₀ := by unfold L₀; positivity
  refine ⟨16+(4*ε*L₀+(L₀*S.energyCost)^2)/ε^2,by positivity,?_⟩
  intro t A h μ ν a b δ hm hn ha hb hd
  have hp := S.price_nonneg hd
  have hv : 0 ≤ S.Hamiltonian μ-S.Hamiltonian ν+δ := by
    linarith only [S.price_sum μ ν δ,S.pay_pos hp hm 0,S.pay_pos hp hn 0]
  apply quadratic_payment hε hL hv (add_nonneg (TestedBound.raw S ha).nonneg
    (TestedBound.raw S hb).nonneg) ((limited_gap μ ν).size_nonneg S.base_gt.le)
  intro hz he
  obtain ⟨ht,j,hj,hu⟩ := hr h hm hn (S.two_tilts ha hb) hz he
  exact hu.le.trans (S.pay_growth h hp hm hn ha hb hc ht hj)

theorem probe_separation (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {A : Supply L} (h : Fits M t A)
      {μ ν : Law L} {a b δ : ℝ}, Centered μ → Centered ν →
      S.TestedBound (S.readError M (raw h) μ) a S.testBase →
      S.TestedBound (S.readError M (raw h) ν) b S.testBase →
      (∀ {Y : Type} [Fintype Y] (D : Direction L Y), S.coupling ν D.law-S.coupling μ D.law ≤ δ) →
      ∀ ρ : Law L, (S.coupling μ ρ-S.coupling ν ρ)^2 ≤
        C*(S.Hamiltonian μ-S.Hamiltonian ν+δ+(a+b)^2) := by
  obtain ⟨C,hC,hq⟩ := S.quadratic_separation hM
  have := S.energyCost_pos
  refine ⟨(2*S.energyCost)^2*C,by positivity,?_⟩
  intro t A h μ ν a b δ hm hn ha hb hd ρ
  have hp : ∀ ξ : Law L, Centered ξ → S.coupling ν ξ-S.coupling μ ξ ≤ δ := by
    intro ξ hξ
    obtain ⟨Y,hY,D,he⟩ := S.test_coupling hξ ν μ
    exact he ▸ hd D
  have hi := pow_le_pow_left₀ (abs_nonneg _) (S.probe_size_bound μ ν ρ) 2
  rw [sq_abs,mul_pow] at hi
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left (hq h hm hn ha hb hp) (sq_nonneg _))

end Sym
end Astra
