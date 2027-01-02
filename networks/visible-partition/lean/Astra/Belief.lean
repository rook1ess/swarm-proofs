module

public import Astra.Message

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter

def pois (t : ℝ) (n : ℕ) := Real.exp (-t) * (t^n / n.factorial)

theorem pois_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ pois t n := by
  unfold pois; positivity

theorem pois_total (t : ℝ) : HasSum (pois t) 1 := by
  have h : HasSum (fun n : ℕ => t^n/(n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  unfold pois
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using h.mul_left (Real.exp (-t))

theorem pois_mean (t : ℝ) : HasSum (fun n => pois t n * (n : ℝ)) t := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  convert (pois_total t).mul_left t using 1
  · funext n
    unfold pois
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · ring

theorem pois_expect (t : ℝ) (f : ℕ → ℝ) :
    poissonAverage f t = ∑' k, pois t k * f k := by
  simp only [pois,poissonAverage,expGenerating,mul_assoc,tsum_mul_left]

namespace Sym
variable {L : Type*} [Fintype L] [Nonempty L] (S : Sym L)
variable {t : ℝ} {μ : Law L}

/-- Conditional on exactly k incoming messages, tilt by the likelihood and map
    to the normalized posterior vector. -/
def tiltRoot (μ : Law L) (k : ℕ) : Measure (Msg L) :=
  ((draws μ k).withDensity (fun v => ENNReal.ofReal (S.norm v))).map S.root

theorem tilt_total (hm : Centered μ) (k : ℕ) : S.tiltRoot μ k Set.univ = 1 := by
  rw [tiltRoot, Measure.map_apply S.root_cont.measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (compact_int S.norm_cont)
      (Eventually.of_forall fun v => (S.norm_pos v).le), S.norm_mean hm, ENNReal.ofReal_one]

theorem tilt_int (μ : Law L) (k : ℕ) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂S.tiltRoot μ k = ∫ v, S.norm v * f (S.root v) ∂draws μ k := by
  rw [tiltRoot, integral_map S.root_cont.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul S.norm_cont.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (S.norm_pos _).le, smul_eq_mul]

/-- Poisson BP on arbitrary Borel laws. The degree is not truncated. -/
def BP (t : ℝ) (μ : Law L) : Measure (Msg L) :=
  Measure.sum (fun k => ENNReal.ofReal (pois t k) • S.tiltRoot μ k)

theorem bp_prob (ht : 0 ≤ t) (hm : Centered μ) : IsProbabilityMeasure (S.BP t μ) := by
  constructor
  rw [BP, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, S.tilt_total hm, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_tsum_of_nonneg (pois_nonneg ht) (pois_total t).summable,
    (pois_total t).tsum_eq, ENNReal.ofReal_one]

def bpLaw (ht : 0 ≤ t) (hm : Centered μ) : Law L :=
  ⟨S.BP t μ,S.bp_prob ht hm⟩

theorem bp_int (ht : 0 ≤ t) (hm : Centered μ) {f : Msg L → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂S.BP t μ = ∑' k, pois t k *
      ∫ v, S.norm v * f (S.root v) ∂draws μ k := by
  have : IsProbabilityMeasure (S.BP t μ) := S.bp_prob ht hm
  have hi : Integrable f (S.BP t μ) := compact_int hf
  unfold BP at hi ⊢
  rw [integral_sum_measure hi]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (pois_nonneg ht _),
    smul_eq_mul,S.tilt_int μ _ hf]

theorem bp_centered (ht : 0 ≤ t) (hm : Centered μ) : Centered (S.bpLaw ht hm) := by
  intro a
  change (∫ u, u.val a ∂S.BP t μ) = _
  rw [S.bp_int ht hm (coord_cont a)]
  simp only [S.root_mean hm, tsum_mul_right, (pois_total t).tsum_eq, one_mul]

def site (μ : Law L) (k : ℕ) := ∫ v, Λ (S.norm v) ∂draws μ k

def ψ (t : ℝ) (μ : Law L) := poissonAverage (S.site μ) t

def coupling (μ ν : Law L) :=
  ∫ u, ∫ v, Λ (S.link u v) ∂ν.toMeasure ∂μ.toMeasure

def Φ (t : ℝ) (μ : Law L) := S.ψ t μ - t/2 * S.coupling μ μ

def Fixed (t : ℝ) (μ : Law L) : Prop := Centered μ ∧ S.BP t μ = μ.toMeasure

def values (t : ℝ) := {z : ℝ | ∃ μ : Law L, S.Fixed t μ ∧ S.Φ t μ = z}

def F (t : ℝ) := sSup (S.values t)

def positiveSet := {t : ℝ | 0 < t ∧ 0 < S.F t}

def threshold := sInf S.positiveSet

end Sym
end Astra
