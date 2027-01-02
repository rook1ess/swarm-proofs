module
public import Visibility.Classes

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]

def aggregate (π : Grouping L C) (u : Msg L) : Msg C where
  val c := ∑ a, if π.val a = c then u.val a else 0
  property := by
    constructor
    · intro c
      apply Finset.sum_nonneg
      intro a _
      split
      · exact u.property.1 a
      · exact le_rfl
    · rw [Finset.sum_comm]
      simp [u.property.2]

theorem aggregate_cont (π : Grouping L C) : Continuous (aggregate π) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro c
  apply continuous_finsetSum
  intro a _
  by_cases h : π.val a = c
  · simpa only [h,↓reduceIte] using coord_cont (L := L) a
  · simp [h,continuous_const]

def projection (π : Grouping L C) (μ : Law L) : Law C :=
  ⟨Measure.map (aggregate π) μ.toMeasure,
    ⟨by rw [Measure.map_apply (aggregate_cont π).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

namespace SBM
variable (M : SBM L) (π : Grouping L C) {t : ℝ} {μ : Law L}

theorem projection_prior (hm : M.HasPrior μ) :
    (M.quotient π).HasPrior (projection π μ) := by
  intro c
  change (∫ v : Msg C, v.val c ∂Measure.map (aggregate π) μ.toMeasure) = _
  rw [integral_map (aggregate_cont π).measurable.aemeasurable (coord_cont c).aestronglyMeasurable]
  have hi (a : L) : Integrable (fun u : Msg L => if π.val a = c then u.val a else 0)
      μ.toMeasure := by
    by_cases ha : π.val a = c
    · simpa only [ha,↓reduceIte] using (compact_int (μ := μ.toMeasure) (coord_cont a))
    · simp [ha]
  simp only [aggregate]
  rw [integral_finsetSum _ (fun a _ => hi a)]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : π.val a = c <;> simp [part,ha,hm _]

def Collapses (μ : Law L) := ∀ a b, π.val a = π.val b → M.Same μ a b

theorem root_reconstruct (hm : M.HasPrior μ) (hp : M.Collapses π μ)
    {k : ℕ} (v : Children L k) (hv : ∀ i, v i ∈ μ.toMeasure.support) (t : ℝ) :
    M.liftMsg π (aggregate π (M.root t v)) = M.root t v := by
  apply Subtype.ext
  funext a
  let z := Real.exp (-t * (M.degree a - 1)) * (∏ i, M.field a (v i)) / M.mass t v
  have he (b) (hab : π.val b = π.val a) :
      (M.root t v).val b = M.prior.weight b * z := by
    have h := hp b a hab
    change M.star t b v / M.mass t v = _
    unfold star z
    rw [M.same_degree hm h,Finset.prod_congr rfl (fun i _ => h _ (hv i))]
    ring
  have hc : (aggregate π (M.root t v)).val (π.val a) =
      (M.coarsePrior π).weight (π.val a) * z := by
    simp only [aggregate, coarsePrior,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : π.val b = π.val a
    · simp [part,hb,he b hb]
    · simp [part,hb]
  change M.prior.weight a * ((aggregate π (M.root t v)).val (π.val a) / _) = _
  rw [hc,he a rfl,mul_div_cancel_left₀ _ (M.coarse_pos π _).ne']

theorem reconstruct (ht : 0 < t) (hm : M.Fixed t μ) (hp : M.Collapses π μ) :
    M.liftLaw π (projection π μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (Measure.map _ μ.toMeasure) = _
  rw [Measure.map_map (M.lift_cont π).measurable (aggregate_cont π).measurable]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with u hu
  apply Subtype.ext
  funext a
  let f := fun w => (M.liftMsg π (aggregate π w)).val a - w.val a
  have hc : Continuous f := ((coord_cont a).comp
    ((M.lift_cont π).comp (aggregate_cont π))).sub (coord_cont a)
  have hz : Kills μ f := by
    apply (M.zero_star_iff ht hm hc).mpr
    intro k v hv
    unfold f
    rw [M.root_reconstruct π hm.1 hp v hv t,sub_self]
  exact sub_eq_zero.mp (hz u hu)

theorem lift_collapses (he : M.Equitable π) (ν : Law C) : M.Collapses π (M.liftLaw π ν) := by
  intro a b hab
  rw [M.same_iff]
  have hc : Continuous (fun u => (M.field a u - M.field b u)^2) :=
    ((M.field_cont a).sub (M.field_cont b)).pow 2
  rw [M.lift_integral π ν hc]
  simp [M.field_lift π he,hab]

/-- Every equitable grouping preserving F merges only labels indistinguishable
for at least one maximizing fixed law, and conversely. -/
theorem value_test (ht : 0 < t) (he : M.Equitable π) :
    (M.quotient π).F t = M.F t ↔
      ∃ μ : Law L, M.Maximizes t μ ∧ M.Collapses π μ := by
  rw [M.quotient_F_eq_iff π he ht.le]
  constructor
  · rintro ⟨ν,_,h⟩
    exact ⟨_,h,M.lift_collapses π he ν⟩
  · rintro ⟨μ,hm,hp⟩
    exact ⟨projection π μ,M.projection_prior π hm.1.1,
      by rw [M.reconstruct π ht hm.1 hp]; exact hm⟩

end SBM
end Visibility
