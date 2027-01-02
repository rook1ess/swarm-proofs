module

public import Astra.Contraction
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

abbrev Balanced (L : Type*) [Fintype L] := {μ : Law L // Centered μ}

variable {L : Type*} [Fintype L]

theorem law_cont {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun μ : ProbabilityMeasure X => ∫ u, f u ∂μ.toMeasure) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨f,hf⟩ : C(X,ℝ))

theorem draws_cont {k : ℕ} {f : Children L k → ℝ} (hf : Continuous f) :
    Continuous (fun μ : Law L => ∫ v, f v ∂draws μ k) := by
  have hp : Continuous (fun μ : Law L =>
      ProbabilityMeasure.pi (fun _ : Fin k => μ)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  exact (law_cont hf).comp hp

theorem centered_closed : IsClosed {μ : Law L | Centered μ} := by
  have he : {μ : Law L | Centered μ} =
      ⋂ a : L, {μ : Law L | (∫ v, v.val a ∂μ.toMeasure) = (qreal L)⁻¹} := by
    ext μ
    simp [Centered]
  rw [he]
  exact isClosed_iInter fun a => isClosed_eq (law_cont (coord_cont a)) continuous_const

instance balancedCompact : CompactSpace (Balanced L) :=
  isCompact_iff_compactSpace.mp centered_closed.isCompact

namespace Sym
variable (S : Sym L) [Nonempty L] {t : ℝ}

def iterateBP (ht : 0 ≤ t) (μ : Balanced L) : Balanced L :=
  ⟨S.bpLaw ht μ.property,S.bp_centered ht μ.property⟩

theorem iter_eq_iff (ht : 0 ≤ t) (μ : Balanced L) :
    S.iterateBP ht μ = μ ↔ S.Fixed t μ.val := by
  constructor
  · intro h
    exact ⟨μ.property,congrArg (fun ν : Balanced L => ν.val.toMeasure) h⟩
  · intro h
    exact Subtype.ext (ProbabilityMeasure.toMeasure_injective h.2)

theorem tilted_bound (μ : Balanced L) (f : C(Msg L,ℝ)) (k : ℕ) :
    ‖∫ v, S.norm v * f (S.root v) ∂draws μ.val k‖ ≤ ‖f‖ := by
  have : IsProbabilityMeasure (S.tiltRoot μ.val k) := ⟨S.tilt_total μ.property k⟩
  rw [← S.tilt_int μ.val k f.continuous]
  simpa using norm_integral_le_of_norm_le_const (μ := S.tiltRoot μ.val k)
    (Eventually.of_forall fun u => f.norm_coe_le_norm u)

theorem bp_continuous (ht : 0 ≤ t) : Continuous (S.iterateBP ht) := by
  apply Continuous.subtype_mk
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  let g := fun k (μ : Balanced L) => pois t k *
    ∫ v, S.norm v * f (S.root v) ∂draws μ.val k
  have he (μ : Balanced L) : (∫ v, f v ∂(S.bpLaw ht μ.property).toMeasure) =
      ∑' k, g k μ := S.bp_int ht μ.property f.continuous
  simp only [he]
  apply continuous_tsum (f := g) _ ((pois_total t).summable.mul_right ‖f‖)
  · intro k μ
    unfold g
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pois_nonneg ht k)]
    exact mul_le_mul_of_nonneg_left (S.tilted_bound μ f k) (pois_nonneg ht k)
  · intro k
    have hc : Continuous (fun v : Children L k => S.norm v * f (S.root v)) :=
      S.norm_cont.mul (f.continuous.comp S.root_cont)
    exact continuous_const.mul ((draws_cont hc).comp continuous_subtype_val)

theorem ψ_continuous (ht : 0 ≤ t) : Continuous (fun μ : Balanced L => S.ψ t μ.val) := by
  let g := fun k (μ : Balanced L) => pois t k * S.site μ.val k
  simp only [ψ,pois_expect]
  apply continuous_tsum (f := g) _ ((pois_mean t).summable.mul_right (Real.log S.upper))
  · intro k μ
    unfold g
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pois_nonneg ht _) (S.site_nonneg _ _)),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.site_upper μ.property k) (pois_nonneg ht k)
  · intro k
    have hc : Continuous (fun v : Children L k => Λ (S.norm v)) :=
      ((S.norm_cont.mul (S.norm_cont.log fun v => (S.norm_pos v).ne')).sub S.norm_cont).add
        continuous_const
    exact continuous_const.mul ((draws_cont hc).comp continuous_subtype_val)

omit [Nonempty L] in
theorem coupling_continuous :
    Continuous (fun z : Law L × Law L => S.coupling z.1 z.2) := by
  let f := fun z : Msg L × Msg L => Λ (S.link z.1 z.2)
  have hc : Continuous f :=
    ((S.link_cont.mul (S.link_cont.log fun z => (S.link_pos _ _).ne')).sub S.link_cont).add
      continuous_const
  have he (z : Law L × Law L) :
      S.coupling z.1 z.2 = ∫ x, f x ∂(z.1.prod z.2).toMeasure :=
    (integral_prod f (μ := z.1.toMeasure) (ν := z.2.toMeasure) (compact_int hc)).symm
  simp only [he]
  exact (law_cont hc).comp ProbabilityMeasure.continuous_prod

theorem Φ_continuous (ht : 0 ≤ t) : Continuous (fun μ : Balanced L => S.Φ t μ.val) :=
  (S.ψ_continuous ht).sub
    (continuous_const.mul (S.coupling_continuous.comp
      (continuous_subtype_val.prodMk continuous_subtype_val)))

theorem fixed_compact (ht : 0 ≤ t) : IsCompact {μ : Balanced L | S.iterateBP ht μ = μ} :=
  (isClosed_eq (S.bp_continuous ht) continuous_id).isCompact

theorem values_compact (ht : 0 ≤ t) : IsCompact (S.values t) := by
  have he : S.values t =
      (fun μ : Balanced L => S.Φ t μ.val) '' {μ | S.iterateBP ht μ = μ} := by
    ext z
    constructor
    · rintro ⟨μ,h,rfl⟩
      exact ⟨⟨μ,h.1⟩,(S.iter_eq_iff ht _).mpr h,rfl⟩
    · rintro ⟨μ,h,rfl⟩
      exact ⟨μ.val,(S.iter_eq_iff ht μ).mp h,rfl⟩
  rw [he]
  exact (S.fixed_compact ht).image (S.Φ_continuous ht)

theorem attained (ht : 0 ≤ t) : ∃ μ : Law L, S.Fixed t μ ∧ S.Φ t μ = S.F t :=
  (S.values_compact ht).sSup_mem ⟨0,S.zero_mem ht⟩

theorem fixed_le {μ : Law L} (ht : 0 ≤ t) (hf : S.Fixed t μ) : S.Φ t μ ≤ S.F t :=
  le_csSup (S.values_compact ht).bddAbove ⟨μ,hf,rfl⟩

theorem F_nonneg (ht : 0 ≤ t) : 0 ≤ S.F t :=
  le_csSup (S.values_compact ht).bddAbove (S.zero_mem ht)

theorem F_pos_iff (ht : 0 ≤ t) :
    0 < S.F t ↔ ∃ μ : Law L, S.Fixed t μ ∧ 0 < S.Φ t μ := by
  constructor
  · obtain ⟨μ,hf,he⟩ := S.attained ht
    exact fun h => ⟨μ,hf,he.symm ▸ h⟩
  · rintro ⟨μ,hf,h⟩
    exact h.trans_le (S.fixed_le ht hf)

end Sym
end Astra
