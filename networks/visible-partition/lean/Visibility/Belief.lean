module
public import Visibility.Messages

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ} {μ : Law L} {k : ℕ}

/-- The unnormalized tilt conditional on the reference child count k.
It need not be a probability measure at fixed k. -/
def tilt (t : ℝ) (μ : Law L) (k : ℕ) : Measure (Msg L) :=
  ((draws μ k).withDensity fun v => ENNReal.ofReal (M.mass t v)).map (M.root t)

theorem tilt_total (t : ℝ) (μ : Law L) (k : ℕ) :
    M.tilt t μ k Set.univ = ENNReal.ofReal (∫ v, M.mass t v ∂draws μ k) := by
  rw [tilt,Measure.map_apply (M.root_cont t).measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (compact_int (M.mass_cont t))
      (Eventually.of_forall fun v => (M.mass_pos t v).le)]

def test (t : ℝ) (f : Msg L → ℝ) (v : Children L k) := M.mass t v * f (M.root t v)

theorem test_cont (t : ℝ) {f : Msg L → ℝ} (hf : Continuous f) :
    Continuous (M.test (k := k) t f) := (M.mass_cont t).mul (hf.comp (M.root_cont t))

theorem tilt_int (t : ℝ) (μ : Law L) (k : ℕ) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂M.tilt t μ k = ∫ v, M.test t f v ∂draws μ k := by
  rw [tilt, integral_map (M.root_cont t).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (M.mass_cont t).measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (M.mass_pos _ _).le,smul_eq_mul,test]

/-- The full Poisson mixture on Borel probability vectors, without truncation. -/
def BP (t : ℝ) (μ : Law L) : Measure (Msg L) :=
  Measure.sum fun k => ENNReal.ofReal (pois t k) • M.tilt t μ k

theorem bp_prob (ht : 0 ≤ t) (hm : M.HasPrior μ) : IsProbabilityMeasure (M.BP t μ) := by
  have hs := (M.mass_moment hm t).sum
  have hn (k : ℕ) : 0 ≤ pois t k * ∫ v, M.mass t v ∂draws μ k :=
    mul_nonneg (pois_nonneg ht k) (integral_nonneg fun v => (M.mass_pos _ _).le)
  constructor
  rw [BP,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,M.tilt_total,smul_eq_mul,← ENNReal.ofReal_mul (pois_nonneg ht _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable,hs.tsum_eq,ENNReal.ofReal_one]

def updateLaw (ht : 0 ≤ t) (hm : M.HasPrior μ) : Law L := ⟨M.BP t μ,M.bp_prob ht hm⟩

theorem series (ht : 0 ≤ t) (hm : M.HasPrior μ) {f : Msg L → ℝ} (hf : Continuous f) :
    Moment μ t (fun _ v => M.test t f v) (∫ u, f u ∂M.BP t μ) := by
  have : IsProbabilityMeasure (M.BP t μ) := M.bp_prob ht hm
  have hi : Integrable f (M.BP t μ) := compact_int hf
  refine ⟨fun _ => M.test_cont _ hf,?_⟩
  unfold BP at hi ⊢
  simpa only [integral_smul_measure,ENNReal.toReal_ofReal (pois_nonneg ht _),
    smul_eq_mul,M.tilt_int t μ _ hf] using hasSum_integral_measure hi

theorem bp_prior (ht : 0 ≤ t) (hm : M.HasPrior μ) : M.HasPrior (M.updateLaw ht hm) := by
  intro a
  have hs := (M.series ht hm (coord_cont a)).sum
  simp only [test,root_weight] at hs
  exact hs.unique (M.star_moment hm t a).sum

def site (t : ℝ) (μ : Law L) (k : ℕ) := ∫ v, Λ (M.mass t v) ∂draws μ k
def psi (t : ℝ) (μ : Law L) := poissonAverage (M.site t μ) t
def H (μ : Law L) := (∫ u, ∫ v, Λ (M.link u v) ∂μ.toMeasure ∂μ.toMeasure) / 2
def potential (t : ℝ) (μ : Law L) := M.psi t μ - t*M.H μ
def Fixed (t : ℝ) (μ : Law L) := M.HasPrior μ ∧ M.BP t μ = μ.toMeasure
def values (t : ℝ) := {z : ℝ | ∃ μ : Law L, M.Fixed t μ ∧ M.potential t μ = z}
def F (t : ℝ) := sSup (M.values t)

def Maximizes (t : ℝ) (μ : Law L) : Prop :=
  M.Fixed t μ ∧ M.potential t μ = M.F t

theorem lambda_mass_cont (t : ℝ) :
    Continuous (fun v : Children L k => Λ (M.mass t v)) :=
  (((M.mass_cont _).mul ((M.mass_cont _).log fun v => (M.mass_pos _ v).ne')).sub
    (M.mass_cont _)).add continuous_const

theorem lambda_link_cont : Continuous (fun z : Msg L × Msg L => Λ (M.link z.1 z.2)) :=
  ((M.link_cont.mul (M.link_cont.log fun z => (M.link_pos z.1 z.2).ne')).sub
    M.link_cont).add continuous_const

theorem H_cont : Continuous M.H := by
  let f := fun z : Msg L × Msg L => Λ (M.link z.1 z.2)
  have he (ν : Law L) : M.H ν = (∫ z, f z ∂(ν.prod ν).toMeasure)/2 := by
    rw [H,← integral_prod f (μ := ν.toMeasure) (ν := ν.toMeasure) (compact_int M.lambda_link_cont)]
    rfl
  simp only [funext he]
  exact ((law_cont M.lambda_link_cont).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))).div_const _

end SBM
end Visibility
