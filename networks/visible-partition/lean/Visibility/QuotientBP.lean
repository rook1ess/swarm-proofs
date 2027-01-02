module
public import Visibility.Lift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {ν : Law C} {t : ℝ}

theorem lift_inj : Function.Injective (M.liftMsg π) := by
  intro x y h
  apply Subtype.ext
  funext c
  obtain ⟨a,rfl⟩ := π.property c
  have he := congrArg (fun z : Msg L => z.val a) h
  exact (div_left_inj₀ (M.coarse_pos π _).ne').mp (mul_left_cancel₀ (M.full a).ne' he)

theorem liftLaw_inj : Function.Injective (M.liftLaw π) := by
  intro x y h
  apply ProbabilityMeasure.toMeasure_injective
  exact ((M.lift_cont π).measurableEmbedding (M.lift_inj π)).map_injective
    (congrArg ProbabilityMeasure.toMeasure h)

theorem lift_update (he : M.Equitable π) (ht : 0 ≤ t)
    (hm : (M.quotient π).HasPrior ν) :
    M.updateLaw ht (M.lift_prior π hm) = M.liftLaw π ((M.quotient π).updateLaw ht hm) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [M.lift_integral π _ f.continuous]
  let g := fun v => f (M.liftMsg π v)
  have hg : Continuous g := f.continuous.comp (M.lift_cont π)
  have hl := (M.series ht (M.lift_prior π hm) f.continuous).sum
  have hr := ((M.quotient π).series ht hm hg).sum
  change (∫ u, f u ∂M.BP t (M.liftLaw π ν)) = ∫ u, g u ∂(M.quotient π).BP t ν
  rw [← hl.tsum_eq,← hr.tsum_eq]
  apply tsum_congr
  intro k
  rw [M.lift_all_integral π ν (M.test_cont t f.continuous)]
  simp only [test,M.mass_lift π he,M.root_lift π he,g]

theorem lift_fixed_iff (he : M.Equitable π) (ht : 0 ≤ t)
    (hm : (M.quotient π).HasPrior ν) :
    M.Fixed t (M.liftLaw π ν) ↔ (M.quotient π).Fixed t ν := by
  have h := M.lift_update π he ht hm
  constructor
  · intro hf
    have hfix : M.updateLaw ht (M.lift_prior π hm) = M.liftLaw π ν :=
      ProbabilityMeasure.toMeasure_injective hf.2
    rw [h] at hfix
    exact ⟨hm,congrArg ProbabilityMeasure.toMeasure (M.liftLaw_inj π hfix)⟩
  · intro hf
    have hfix : (M.quotient π).updateLaw ht hm = ν :=
      ProbabilityMeasure.toMeasure_injective hf.2
    rw [hfix] at h
    exact ⟨M.lift_prior π hm,congrArg ProbabilityMeasure.toMeasure h⟩

theorem lift_H (he : M.Equitable π) (ν : Law C) :
    M.H (M.liftLaw π ν) = (M.quotient π).H ν := by
  let Q := M.quotient π
  have hh (u) : (∫ v, Λ (M.link (M.liftMsg π u) v) ∂(M.liftLaw π ν).toMeasure) =
      ∫ v, Λ (Q.link u v) ∂ν.toMeasure := by
    have hc : Continuous (fun v => Λ (M.link (M.liftMsg π u) v)) :=
      M.lambda_link_cont.comp (continuous_const.prodMk continuous_id)
    rw [M.lift_integral π ν hc]
    simp only [M.link_lift π he,Q]
  let f := fun u v => Λ (M.link u v)
  have hc := continuous_parametric_integral_of_continuous
    (μ := (M.liftLaw π ν).toMeasure) (f := f) M.lambda_link_cont isCompact_univ
  simp only [Measure.restrict_univ] at hc
  unfold H
  rw [M.lift_integral π ν hc]
  simp only [f,hh,Q]

theorem lift_potential (he : M.Equitable π) (t : ℝ) (ν : Law C) :
    M.potential t (M.liftLaw π ν) = (M.quotient π).potential t ν := by
  have hs (k) : M.site t (M.liftLaw π ν) k = (M.quotient π).site t ν k := by
    rw [site,M.lift_all_integral π ν (M.lambda_mass_cont t)]
    simp only [M.mass_lift π he,site]
  rw [potential,potential,M.lift_H π he,psi,psi,funext hs]

theorem quotient_F_le (he : M.Equitable π) (ht : 0 ≤ t) :
    (M.quotient π).F t ≤ M.F t := by
  obtain ⟨ν,hf,hv⟩ := (M.quotient π).attained ht
  rw [← hv,← M.lift_potential π he]
  exact M.fixed_le ht ((M.lift_fixed_iff π he ht hf.1).mpr hf)

/-- Exact equality criterion without uniqueness assumptions. -/
theorem quotient_F_eq_iff (he : M.Equitable π) (ht : 0 ≤ t) :
    (M.quotient π).F t = M.F t ↔
      ∃ ν : Law C, (M.quotient π).HasPrior ν ∧ M.Maximizes t (M.liftLaw π ν) := by
  constructor
  · intro h
    obtain ⟨ν,hf,hv⟩ := (M.quotient π).attained ht
    exact ⟨ν,hf.1,(M.lift_fixed_iff π he ht hf.1).mpr hf,
      (M.lift_potential π he t ν).trans (hv.trans h)⟩
  · rintro ⟨ν,hm,hf,hv⟩
    refine le_antisymm (M.quotient_F_le π he ht) ?_
    rw [← hv,M.lift_potential π he]
    exact (M.quotient π).fixed_le ht ((M.lift_fixed_iff π he ht hm).mp hf)

end SBM
end Visibility
