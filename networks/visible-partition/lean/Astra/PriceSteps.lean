module

public import Astra.LayerPay

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Supply

theorem geometric_steps {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (z : ℕ → ℝ)
    (hz : ∀ j, 0 ≤ z j) (h : ∀ j, q*z (j+1) ≤ z j+r) {j J : ℕ} (hj : j ≤ J) :
    z j ≤ (1+1/q)^J*(z 0+r) := by
  have ht (i : ℕ) : z i+r ≤ (1+1/q)^i*(z 0+r) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+1/q))
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      have hv := (le_div_iff₀ hq).mpr (by rw [mul_comm];exact h i : z (i+1)*q ≤ z i+r)
      linarith only [hv,hz i]
  apply ((le_add_of_nonneg_right hr).trans (ht j)).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp;positivity) hj)
    (add_nonneg (hz 0) hr)

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {M t a b δ : ℝ} {μ ν α β : Law L} {A : Supply L}
    (h : Fits M t A) (hp : NonnegTest (S.signedPrice μ ν δ))

omit [DecidableEq L] in
include hp in
theorem pay_pos (hm : Centered α) (j : ℕ) :
    0 ≤ S.layerPay μ ν δ α j := hp.2 _ (S.layer_center hm j)

include hp in
theorem pay_step (hm : Centered α)
    (he : S.TestedBound (S.readError M (raw h) α) a S.testBase) (j : ℕ) :
    Real.exp (-M)*t*S.layerPay μ ν δ α (j+1) ≤ S.layerPay μ ν δ α j +
      S.energyCost*(a*sizeAt S.testBase (gapEval μ ν)) := by
  have hc : Centered (raw h α) := by rw [raw_eq h ⟨α,hm⟩]; exact (input h _).property
  let γ := S.bpLaw h.pos.le hc
  have hv : sizeAt S.testBase (gapEval α γ) ≤ a := by
    apply SampleBound.size_le
    intro k f hf
    have ho := TestedBound.raw S he k f hf
    rw [readError,S.read_value h.pos.le hc hf.cont] at ho
    exact ho
  have hb := S.single_lower h hm (S.layers_positive hp j)
  rw [S.read_value h.pos.le hc (S.layers_positive hp j).1] at hb
  have hu : Real.exp (-M)*t*S.layerPay μ ν δ α (j+1) ≤ S.layerPay μ ν δ γ j := by
    rw [layerPay,layerPay,S.layer_int _ hp.1,S.layer_int _ hp.1]
    exact hb
  have hg := S.price_mixed μ ν δ j hv
  linarith only [hu,(abs_le.mp hg).1]

include hp in
theorem pay_growth (hm : Centered μ) (hn : Centered ν)
    (he : S.TestedBound (S.readError M (raw h) μ) a S.testBase)
    (hg : S.TestedBound (S.readError M (raw h) ν) b S.testBase)
    {c : ℝ} (hc : 0 < c) (ht : c ≤ t) {j J : ℕ} (hj : j ≤ J) :
    |S.fadedPair j (gapEval μ ν)| ≤
      (1+1/(Real.exp (-M)*c))^J * (2*(S.Hamiltonian μ-S.Hamiltonian ν+δ) +
        S.energyCost*((a+b)*sizeAt S.testBase (gapEval μ ν))) := by
  let z i := S.layerPay μ ν δ μ i+S.layerPay μ ν δ ν i
  have hz i : 0 ≤ z i := add_nonneg (S.pay_pos hp hm i) (S.pay_pos hp hn i)
  rw [← S.price_difference μ ν δ j,← S.price_sum μ ν δ]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (S.pay_pos hp hm j),abs_of_nonneg (S.pay_pos hp hn j)]
  apply geometric_steps (mul_pos (Real.exp_pos _) hc)
    (mul_nonneg S.energyCost_pos.le (mul_nonneg
      (add_nonneg (TestedBound.raw S he).nonneg (TestedBound.raw S hg).nonneg)
      ((limited_gap _ _).size_nonneg S.base_gt.le))) z hz _ hj
  intro i
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) (hz _)).trans
  unfold z
  linarith only [S.pay_step h hp hm he i,S.pay_step h hp hn hg i]

end Sym
end Astra
