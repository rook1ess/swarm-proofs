module

public import Astra.SampleChord

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter
variable {L : Type} [Fintype L] {μ ν : Law L} {r : ℝ}

theorem power_cap (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k:ℝ)^2 ≤ C*r^k := by
  have hp : ‖r⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ hr
  have hh := summable_pow_mul_geometric_of_norm_lt_one 2 hp
  let f := fun k : ℕ => (k:ℝ)^2*(r⁻¹)^k
  have hf : ∀ i, 0 ≤ f i := fun _ => by unfold f; positivity
  have h : 0 ≤ ∑' k, f k := tsum_nonneg hf
  refine ⟨(∑' k, f k)+1,by positivity,fun k => ?_⟩
  have hv : f k ≤ ∑' j, f j := hh.le_tsum k (fun j _ => hf j)
  rw [show f k = (k:ℝ)^2/r^k by rw [div_eq_mul_inv,← inv_pow],div_le_iff₀ (by positivity)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

theorem size_ordered (L : Type) [Fintype L] [Nontrivial L] (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : Law L, Refines μ ν →
      SampleBound (gapEval ν μ) (C*gapEval ν μ purity) r := by
  obtain ⟨B,hB,h⟩ := power_cap hr
  have := qpos L
  refine ⟨B*qreal L,by positivity,fun μ ν ho k f hf => ?_⟩
  apply (hf.ordered ho).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h k) (qpos L).le) (purity_mono ho)).trans_eq
  ring

theorem evalLaw_abs (μ : Law L) {f : Msg L → ℝ} {c : ℝ} (h : ∀ u, |f u| ≤ c) :
    |evalLaw μ f| ≤ c := by
  rw [evalLaw,← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using!
    norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := f) (C := c)
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact h _)

theorem gap_cap (μ ν : Law L) (hr : 1 < r) : sizeAt r (gapEval μ ν) ≤ 2 := by
  apply SampleBound.size_le
  intro k f hf
  exact (abs_sub _ _).trans ((add_le_add (evalLaw_abs μ hf.bound)
    (evalLaw_abs ν hf.bound)).trans (by rw [one_add_one_eq_two]; exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr.le)))

namespace Sym
variable [Nontrivial L] (S : Sym L)
theorem probe_size_bound (μ ν ρ : Law L) :
    |S.coupling μ ρ-S.coupling ν ρ| ≤
      2*S.energyCost*sizeAt S.testBase (gapEval μ ν) := by
  have hh := S.mixed_bound μ ν ρ (trivialLaw L)
  have ht (u : Msg L) :
      gapEval ρ (trivialLaw L) (fun v => Λ (S.link u v)) = S.probe ρ u := by
    rw [gapEval,show (∫ v, Λ (S.link u v) ∂(trivialLaw L).toMeasure) =
      Λ (S.link u (origin L)) from integral_dirac _ _,link_origin,Λ_one,sub_zero]
    rfl
  simp_rw [ht] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gap_cap ρ (trivialLaw L) S.base_gt) ((limited_gap μ ν).size_nonneg S.base_gt.le))
    S.energyCost_pos.le).trans_eq
  ring

theorem tilt_ordered :
    ∃ B : ℝ, 0 < B ∧ ∀ μ ν : Law L, Refines μ ν →
      S.TestedBound (gapEval ν μ) (B*gapEval ν μ purity) S.testBase := by
  obtain ⟨A,hA,h⟩ := size_ordered L S.residual_gt
  have := one_pos.trans S.residual_gt
  have := one_pos.trans_le S.upper_ge
  refine ⟨S.upper*(A*S.residualRate),by positivity,fun μ ν ho => ?_⟩
  obtain ⟨M,hM⟩ := (limited_gap ν μ).2
  have hv := S.upgrade (linear_gap ν μ) hM S.residual_gt.le S.floor_gt.le S.residual_retry (h μ ν ho)
  exact TestedBound.weaken S hv (by apply le_of_eq;ring) (one_pos.trans S.floor_gt).le S.floor_lt.le

end Sym
end Astra
