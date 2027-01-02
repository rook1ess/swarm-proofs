module

public import Astra.Interaction

@[expose] public section
noncomputable section
namespace Astra

open MeasureTheory

theorem Λ_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Λ (x*y) = Λ x + x*Λ y + (x*Real.log x)*(y-1) := by
  simp only [Λ,Real.log_mul hx.ne' hy.ne']
  ring

theorem draws_cons {L : Type*} [Fintype L] (μ : Law L) (k : ℕ)
    {f : Children L (k+1) → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂draws μ (k+1)) =
      ∫ v, ∫ u, f (Fin.cons u v) ∂μ.toMeasure ∂draws μ k := by
  let M := fun _ : Fin (k+1) => μ.toMeasure
  have hp := (measurePreserving_piFinSuccAbove M 0).symm
  have hi : Integrable f (draws μ (k+1)) := compact_int hf
  unfold draws
  rw [← hp.integral_comp']
  rw [integral_prod_symm]
  · simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
      Equiv.coe_fn_mk, cast_eq, Fin.zero_succAbove]
    rfl
  · exact (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi

namespace Sym
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L) {μ : Law L} {k : ℕ}

theorem norm_cons (u : Msg L) (v : Children L k) :
    S.norm (Fin.cons u v : Children L (k+1)) = S.norm v * S.link (S.root v) u := by
  rw [link_rows, Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext a
    rw [← mul_assoc, root_weight]
  conv_lhs => unfold norm
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [branch, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

omit [Nonempty L] in
theorem log_link_cont (u : Msg L) : Continuous (fun v => Λ (S.link u v)) := by
  have hc := S.link_cont_right u
  exact ((hc.mul (hc.log fun v => (S.link_pos u v).ne')).sub hc).add continuous_const

theorem site_increment (hm : Centered μ) (v : Children L k) :
    (∫ u : Msg L, Λ (S.norm (Fin.cons u v : Children L (k+1))) ∂μ.toMeasure) =
      Λ (S.norm v) + S.norm v * S.probe μ (S.root v) := by
  simp only [S.norm_cons,Λ_mul (S.norm_pos _) (S.link_pos _ _)]
  have h₀ : Integrable (fun u => Λ (S.link (S.root v) u)) μ.toMeasure :=
    compact_int (S.log_link_cont _)
  have h₁ : Integrable (fun u => S.link (S.root v) u - 1) μ.toMeasure :=
    (compact_int (S.link_cont_right _)).sub (integrable_const _)
  have h₂ : Integrable (fun u => Λ (S.norm v) + S.norm v*Λ (S.link (S.root v) u))
      μ.toMeasure := (integrable_const _).add (h₀.const_mul _)
  rw [integral_add h₂ (h₁.const_mul _),integral_add (integrable_const _) (h₀.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (compact_int (S.link_cont_right _))
      (integrable_const _),S.link_mean hm]
  simp [probe]

theorem site_succ (hm : Centered μ) (k : ℕ) :
    S.site μ (k+1) - S.site μ k =
      ∫ v, S.norm v * S.probe μ (S.root v) ∂draws μ k := by
  have hc (j : ℕ) : Continuous (fun v : Children L j => Λ (S.norm v)) :=
    ((S.norm_cont.mul (S.norm_cont.log fun v => (S.norm_pos v).ne')).sub S.norm_cont).add
      continuous_const
  have hi : Integrable (fun v => S.norm v * S.probe μ (S.root v)) (draws μ k) :=
    compact_int (S.norm_cont.mul ((S.probe_cont μ).comp S.root_cont))
  unfold site
  rw [draws_cons μ k (hc (k+1))]
  simp only [S.site_increment hm]
  rw [integral_add (compact_int (hc k)) hi, add_sub_cancel_left]

variable [Nontrivial L]

theorem site_linear (hm : Centered μ) (k : ℕ) :
    |S.site μ k| ≤ Real.log S.upper * ((k : ℝ)+1) := by
  rw [abs_of_nonneg (S.site_nonneg μ k)]
  linarith [S.site_upper hm k,Real.log_nonneg S.upper_ge]

/-- Differentiation of the full, untruncated Poisson site term. -/
theorem ψ_deriv {t : ℝ} (ht : 0 ≤ t) (hm : Centered μ) :
    HasDerivAt (fun u => S.ψ u μ) (S.coupling (S.bpLaw ht hm) μ) t := by
  have hh := poissonAverage_hasDerivAt _ _ (Real.log_nonneg S.upper_ge) (S.site_linear hm) t
  have he : S.coupling (S.bpLaw ht hm) μ =
      poissonAverage (fun k => S.site μ (k+1) - S.site μ k) t := by
    change (∫ u, S.probe μ u ∂S.BP t μ) = _
    rw [S.bp_int ht hm (S.probe_cont μ),pois_expect]
    simp only [S.site_succ hm]
  rw [he]
  exact hh

theorem Φ_fixed_deriv {t : ℝ} (ht : 0 ≤ t) (hf : S.Fixed t μ) :
    HasDerivAt (fun u => S.Φ u μ) (S.coupling μ μ / 2) t := by
  have h := S.ψ_deriv ht hf.1
  rw [show S.bpLaw ht hf.1 = μ from ProbabilityMeasure.toMeasure_injective hf.2] at h
  convert h.sub (((hasDerivAt_id' t).div_const 2).mul_const (S.coupling μ μ)) using 1 <;> try rfl
  ring

theorem positive_fixed_slope {t : ℝ} (ht : 0 ≤ t) (hf : S.Fixed t μ)
    (hh : μ ≠ trivialLaw L) : 0 < deriv (fun u => S.Φ u μ) t := by
  rw [(S.Φ_fixed_deriv ht hf).deriv]
  exact half_pos (S.coupling_pos hh)

end Sym
end Astra
