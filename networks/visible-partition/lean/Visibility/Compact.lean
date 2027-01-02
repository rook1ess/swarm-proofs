module
public import Visibility.Envelope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real MeasureTheory

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ}

abbrev Domain := {μ : Law L // M.HasPrior μ}

theorem prior_closed : IsClosed {μ : Law L | M.HasPrior μ} := by
  have he : {μ : Law L | M.HasPrior μ} =
      ⋂ a : L, {μ : Law L | ∫ v, v.val a ∂μ.toMeasure = M.prior.weight a} := by
    ext μ
    simp [HasPrior]
  rw [he]
  exact isClosed_iInter fun a => isClosed_eq (law_cont (coord_cont a)) continuous_const

instance domainCompact : CompactSpace M.Domain :=
  isCompact_iff_compactSpace.mp M.prior_closed.isCompact

def iterateBP (ht : 0 ≤ t) (μ : M.Domain) : M.Domain :=
  ⟨M.updateLaw ht μ.property,M.bp_prior ht μ.property⟩

theorem iter_eq_iff (ht : 0 ≤ t) (μ : M.Domain) :
    M.iterateBP ht μ = μ ↔ M.Fixed t μ.val := by
  constructor
  · intro h
    exact ⟨μ.property,congrArg (fun ν : M.Domain => ν.val.toMeasure) h⟩
  · intro h
    exact Subtype.ext (ProbabilityMeasure.toMeasure_injective h.2)

theorem bp_continuous (ht : 0 ≤ t) : Continuous (M.iterateBP ht) := by
  obtain ⟨b,_,hb⟩ := M.bound
  apply Continuous.subtype_mk
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  let g := fun k (μ : M.Domain) => pois t k *
    ∫ v, M.test t f v ∂draws μ.val k
  have he (μ : M.Domain) : (∫ v, f v ∂(M.updateLaw ht μ.property).toMeasure) =
      ∑' k, g k μ := (M.series ht μ.property f.continuous).sum.tsum_eq.symm
  simp only [he]
  apply continuous_tsum (f := g) _ (((pois_geom t b).mul_left (exp t)).mul_right ‖f‖)
  · intro k μ
    unfold g
    rw [norm_mul, Real.norm_of_nonneg (pois_nonneg ht k)]
    apply (mul_le_mul_of_nonneg_left (M.test_bound hb ht μ.val f k) (pois_nonneg ht k)).trans_eq
    ring
  · intro k
    exact continuous_const.mul ((draws_cont (M.test_cont t f.continuous)).comp
      continuous_subtype_val)

theorem psi_continuous (ht : 0 ≤ t) : Continuous (M.psi t) := by
  obtain ⟨b,_,hb⟩ := M.bound
  let g := fun k (μ : Law L) => pois t k * M.site t μ k
  have he (μ : Law L) : M.psi t μ = ∑' k, g k μ := (M.site_sum ht μ).tsum_eq.symm
  rw [funext he]
  apply continuous_tsum (f := g) _
    (((pois_geom t (b^2)).mul_left (exp t ^ 2)).add (pois_total t).summable)
  · intro k μ
    unfold g
    rw [norm_mul, Real.norm_of_nonneg (pois_nonneg ht k)]
    apply (mul_le_mul_of_nonneg_left (M.site_bound hb ht μ k) (pois_nonneg ht k)).trans_eq
    ring
  · intro k
    exact continuous_const.mul (draws_cont (M.lambda_mass_cont t))

theorem potential_cont (ht : 0 ≤ t) : Continuous (M.potential t) :=
  (M.psi_continuous ht).sub (continuous_const.mul M.H_cont)

theorem fixed_compact (ht : 0 ≤ t) : IsCompact {μ : Law L | M.Fixed t μ} := by
  have he : {μ : Law L | M.Fixed t μ} =
      Subtype.val '' {μ : M.Domain | M.iterateBP ht μ = μ} := by
    ext μ
    constructor
    · intro h
      exact ⟨⟨μ,h.1⟩,(M.iter_eq_iff ht _).mpr h,rfl⟩
    · rintro ⟨ν,hν,rfl⟩
      exact (M.iter_eq_iff ht ν).mp hν
  rw [he]
  exact (isClosed_eq (M.bp_continuous ht) continuous_id).isCompact.image continuous_subtype_val

theorem values_compact (ht : 0 ≤ t) : IsCompact (M.values t) :=
  (M.fixed_compact ht).image (M.potential_cont ht)

theorem fixed_le {μ : Law L} (ht : 0 ≤ t) (hf : M.Fixed t μ) : M.potential t μ ≤ M.F t :=
  le_csSup (M.values_compact ht).bddAbove ⟨μ,hf,rfl⟩

end SBM
end Visibility
