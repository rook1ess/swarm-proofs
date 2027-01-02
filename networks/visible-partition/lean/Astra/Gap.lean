module

public import Astra.Variance

@[expose] public section
noncomputable section
namespace Astra.Sym
open MeasureTheory

variable {L : Type*} [Fintype L] [Nontrivial L] (S : Sym L)
variable {t ε R : ℝ} {μ : Law L}

theorem spread_point (he : 0 < ε) {k : ℕ} (z : Children L k) :
    S.norm z * (∑ a, bias a (S.root z)^2) ≤
      (1+ε)*(∑ a, (S.branch a z-1)^2) + (qreal L*(qreal L^2/ε))*(S.norm z-1)^2 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => S.normalized_le he z a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (S.centered_sos z) (by positivity))
    (mul_assoc (qreal L) _ _).ge)

theorem spread_bound (ht : 0 ≤ t) (hm : Centered μ) (he : 0 < ε) :
    spread (S.bpLaw ht hm) ≤ (1+ε)*diagExp μ (t*S.r^2) +
      (qreal L*(qreal L^2/ε))*avgExp μ (t*S.r^2) := by
  have hc : Continuous (fun u : Msg L => ∑ a, bias a u ^ 2) :=
    continuous_finsetSum _ fun a _ => (bias_cont a).pow 2
  rw [spread_integral]
  exact (S.posterior_moment ht hm hc).mono (((S.diag_moment hm t).scale (1+ε)).add
    ((S.avg_moment hm t).scale (qreal L*(qreal L^2/ε)))) ht (fun _ z => S.spread_point he z)

def errorCoeff (L : Type*) [Fintype L] (ε : ℝ) := (1+ε)*qreal L + qreal L*(qreal L^2/ε)

theorem small_spread (ht : 0 ≤ t) (hm : Centered μ) (he : 0 < ε)
    (hr : t*S.r^2 ≤ 1) (hx : spread μ ≤ 1) :
    spread (S.bpLaw ht hm) ≤
      (1+ε)*(t*S.r^2)*spread μ + errorCoeff L ε * spread μ ^ 2 := by
  have hp := mul_nonneg ht (sq_nonneg S.r)
  have := qpos L
  apply (S.spread_bound ht hm he).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (diagExp_le hp hr hx) (by positivity : 0 ≤ 1+ε))
    (mul_le_mul_of_nonneg_left (avgExp_le hp hr hx)
      (by positivity : 0 ≤ qreal L*(qreal L^2/ε)))).trans_eq
  unfold errorCoeff
  ring

/-- Uniform separation of all nontrivial fixed points below any strict KS cutoff. -/
theorem fixed_gap (hR : R*S.r^2 < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ R → ∀ μ : Law L,
      S.Fixed t μ → μ ≠ trivialLaw L → δ ≤ spread μ := by
  let ε := (1-R*S.r^2)/2
  have he : 0 < ε := by unfold ε; linarith
  have hq := qpos L
  have hk : 0 < errorCoeff L ε := by unfold errorCoeff; positivity
  refine ⟨min 1 (ε/errorCoeff L ε),by positivity,?_⟩
  intro t ht htR μ hf hne
  by_cases hx : spread μ ≤ 1
  · apply (min_le_right _ _).trans
    have hr := (mul_le_mul_of_nonneg_right htR (sq_nonneg _)).trans hR.le
    have hh := S.small_spread ht hf.1 he hr hx
    rw [show S.bpLaw ht hf.1 = μ from ProbabilityMeasure.toMeasure_injective hf.2] at hh
    have h₁ : (1+ε)*(t*S.r^2) ≤ 1-ε := by
      have h₂ := mul_le_mul_of_nonneg_right htR (sq_nonneg S.r)
      have h₃ := mul_le_mul_of_nonneg_left hr he.le
      unfold ε at *
      linarith
    have hp := spread_pos hne
    rw [div_le_iff₀ hk]
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  · exact (min_le_left _ _).trans (not_le.mp hx).le

end Astra.Sym
