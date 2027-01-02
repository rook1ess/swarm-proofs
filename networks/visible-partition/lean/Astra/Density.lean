module

public import Astra.Monotone

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

theorem poisson_inc (f : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ k, |f k| ≤ K*((k : ℝ)+1)) (hi : ∀ k, f k ≤ f (k+1))
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    poissonAverage f u ≤ poissonAverage f t := by
  apply Binary.slope_mono (f := poissonAverage f)
    (df := poissonAverage (fun k => f (k+1) - f k)) hut
    (fun t _ => poissonAverage_hasDerivAt f K hK hb t)
  intro v hv
  rw [pois_expect]
  exact tsum_nonneg fun k => mul_nonneg (pois_nonneg (hu.trans hv.1.le) k) (sub_nonneg.mpr (hi k))

namespace Sym
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L)
  {t u : ℝ} {μ ν : Law L}

theorem density_mono (hm : Centered μ) (hu : 0 ≤ u) (ht : 0 ≤ t) (hut : u ≤ t) :
    Refines (S.bpLaw hu hm) (S.bpLaw ht hm) := by
  intro f hf
  let g : C(Msg L,ℝ) := ⟨f,hf.1⟩
  let a := fun k => ∫ z, S.tested f z ∂draws μ k
  have he (s : ℝ) (hs : 0 ≤ s) :
      (∫ z, f z ∂(S.bpLaw hs hm).toMeasure) = poissonAverage a s := by
    rw [pois_expect]
    exact (S.test_series hs hm hf.1).tsum_eq.symm
  rw [he _ hu,he _ ht]
  apply poisson_inc a (norm_nonneg g) _ (S.leaf_increases hm hf) hu hut
  intro k
  rw [← Real.norm_eq_abs]
  have h : ‖a k‖ ≤ ‖g‖ := S.tilted_bound ⟨μ,hm⟩ g k
  exact h.trans (le_mul_of_one_le_right (norm_nonneg _) (by simp))

theorem probe_supported (hm : Centered μ) : Supported (S.probe μ) := by
  have h := S.probe_diff_supported (origin_le hm)
  have he (u : Msg L) : S.probe (trivialLaw L) u = 0 := by
    change ∫ v, Λ (S.link u v) ∂Measure.dirac (origin L) = _
    rw [integral_dirac, S.link_origin, Λ_one]
  simpa only [he, sub_zero] using h

theorem coupling_inc (h : Refines μ ν) {ξ : Law L} (hc : Centered ξ) :
    S.coupling μ ξ ≤ S.coupling ν ξ :=
  h _ (S.probe_supported hc)

variable [Nontrivial L]

theorem fixed_support {d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hf : S.Fixed d μ) :
    S.Φ d μ + (t-d)*(S.coupling μ μ/2) ≤ S.Φ t μ := by
  let a := S.coupling μ μ
  let g := fun s => S.ψ s μ - s*a
  let v := fun s => S.coupling (S.bpLaw (t := max s 0) (le_max_right _ _) hf.1) μ - a
  have hder (s : ℝ) (hs : 0 ≤ s) : HasDerivAt g (v s) s := by
    have h := (S.ψ_deriv hs hf.1).sub ((hasDerivAt_id' s).mul_const a)
    have he : S.bpLaw (t := max s 0) (le_max_right _ _) hf.1 = S.bpLaw hs hf.1 := by
      apply ProbabilityMeasure.toMeasure_injective
      change S.BP (max s 0) μ = S.BP s μ
      rw [max_eq_left hs]
    unfold v
    rw [he]
    simp only [one_mul] at h
    exact h
  have he : S.bpLaw hd hf.1 = μ := ProbabilityMeasure.toMeasure_injective hf.2
  have hv (s : ℝ) (hs : 0 ≤ s) : v s = S.coupling (S.bpLaw hs hf.1) μ - a := by
    have h : S.bpLaw (t := max s 0) (le_max_right _ _) hf.1 = S.bpLaw hs hf.1 :=
      ProbabilityMeasure.toMeasure_injective (show S.BP (max s 0) μ = S.BP s μ by rw [max_eq_left hs])
    unfold v; rw [h]
  have htang : g d ≤ g t := by
    rcases le_total d t with h | h
    · apply Binary.slope_mono (f := g) (df := v) h (fun s hs => hder s (hd.trans hs.1))
      intro s hs
      have h₀ := hd.trans hs.1.le
      have hm := S.coupling_inc (S.density_mono hf.1 hd h₀ hs.1.le) hf.1
      rw [he] at hm
      rw [hv s h₀]
      exact sub_nonneg.mpr hm
    · apply neg_le_neg_iff.mp
      apply Binary.slope_mono (f := fun s => -g s) (df := fun s => -v s)
        h (fun s hs => (hder s (ht.trans hs.1)).neg)
      intro s hs
      have h₀ := ht.trans hs.1.le
      have hm := S.coupling_inc (S.density_mono hf.1 h₀ hd hs.2.le) hf.1
      rw [he] at hm
      rw [hv s h₀]
      exact neg_nonneg.mpr (sub_nonpos.mpr hm)
  unfold g a at htang
  unfold Φ
  linarith

end Sym
end Astra
