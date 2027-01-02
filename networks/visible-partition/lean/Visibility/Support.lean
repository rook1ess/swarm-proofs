module
public import Visibility.QuotientBP

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

variable {L : Type*} [Fintype L] {k : ℕ} {μ : Law L}

theorem children_mem {v : Children L k} (hv : ∀ i, v i ∈ μ.toMeasure.support) :
    v ∈ (draws μ k).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hu
  rw [nhds_pi] at hu
  obtain ⟨I,_,s,hs,hi⟩ := Filter.mem_pi.mp hu
  have hsub : Set.univ.pi s ⊆ U := fun _ h => hi fun i _ => h i (Set.mem_univ _)
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [draws,Measure.pi_pi]
  apply pos_of_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((Measure.mem_support_iff_forall _).mp (hv i) (s i) (hs i)).ne'

theorem children_ae (μ : Law L) (k : ℕ) :
    ∀ᵐ v ∂draws μ k, ∀ i, v i ∈ μ.toMeasure.support := by
  apply ae_all_iff.mpr
  intro i
  have h := measurePreserving_eval (fun _ : Fin k => μ.toMeasure) i
  exact h.quasiMeasurePreserving.ae (p := fun u => u ∈ μ.toMeasure.support) Measure.support_mem_ae

def Kills (μ : Law L) (f : Msg L → ℝ) := ∀ u ∈ μ.toMeasure.support, f u = 0

theorem kills_iff {f : Msg L → ℝ} (h : Continuous f) :
    Kills μ f ↔ ∫ u, f u ^ 2 ∂μ.toMeasure = 0 := by
  constructor
  · intro hf
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with u hu
    simp [hf _ hu]
  · intro hz u hu
    exact sq_eq_zero_iff.mp (zero_on_support (h.pow 2) (fun _ => sq_nonneg _) hz hu)

def NullDir (μ : Law L) (c : L → ℝ) := Kills μ (linearTest c)

namespace SBM
variable (M : SBM L) {t : ℝ}

theorem zero_star_iff (ht : 0 < t) (hμ : M.Fixed t μ) {f : Msg L → ℝ} (hc : Continuous f) :
    Kills μ f ↔ ∀ (k : ℕ) (v : Children L k), (∀ i, v i ∈ μ.toMeasure.support) →
      f (M.root t v) = 0 := by
  let g := fun v => f v ^ 2
  have hg : Continuous g := hc.pow 2
  have hs := (M.series ht.le hμ.1 hg).sum
  rw [hμ.2] at hs
  have hp (k : ℕ) (v : Children L k) : 0 ≤ M.test t g v :=
    mul_nonneg (M.mass_pos t v).le (sq_nonneg _)
  have hn (k : ℕ) : 0 ≤ pois t k * ∫ z, M.test t g z ∂draws μ k :=
    mul_nonneg (pois_nonneg ht.le k) (integral_nonneg (hp k))
  rw [kills_iff hc]
  constructor
  · intro he k v hv
    have hz := (hs.summable.le_tsum k (fun j _ => hn j)).trans_eq (hs.tsum_eq.trans he)
    have hk : 0 < pois t k := by unfold pois; positivity
    have hi := (mul_eq_zero.mp (le_antisymm hz (hn k))).resolve_left hk.ne'
    have hx := zero_on_support (M.test_cont t hg) (hp k) hi (children_mem hv)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (M.mass_pos _ _).ne')
  · intro h
    change (∫ u, g u ∂μ.toMeasure) = _
    apply hs.unique
    refine (hasSum_zero (β := ℕ) (α := ℝ)).congr_fun ?_
    intro k
    apply mul_eq_zero_of_right
    apply integral_eq_zero_of_ae
    filter_upwards [children_ae μ k] with v hv
    simp [test,g,h k v hv]

theorem zero_linear_iff (ht : 0 < t) (hμ : M.Fixed t μ) (c : L → ℝ) :
    NullDir μ c ↔ ∀ (k : ℕ) (v : Children L k), (∀ i, v i ∈ μ.toMeasure.support) →
      ∑ a, c a * M.star t a v = 0 := by
  rw [NullDir,M.zero_star_iff ht hμ (linear_cont c)]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro v
  have h : M.mass t v * linearTest c (M.root t v) = ∑ a, c a * M.star t a v := by
    rw [linearTest,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_left_comm,M.root_weight]
  rw [← h, mul_eq_zero,or_iff_right (M.mass_pos _ _).ne']

/-- The annihilator is stable under multiplication by every incoming
likelihood. This permits finite interpolation on the indistinguishability classes. -/
theorem null_mul (ht : 0 < t) (hμ : M.Fixed t μ) {c : L → ℝ} (hc : NullDir μ c)
    {u : Msg L} (hu : u ∈ μ.toMeasure.support) (r : ℝ) :
    NullDir μ (fun a => c a * (M.field a u - r)) := by
  rw [M.zero_linear_iff ht hμ] at hc ⊢
  intro k v hv
  have hw : ∀ j, insertChild 0 u v j ∈ μ.toMeasure.support := by
    intro j
    refine Fin.succAboveCases 0 ?_ (fun i => ?_) j
    · simpa [insertChild]
    · simpa [insertChild] using hv i
  have h1 := hc (k+1) _ hw
  simp only [star_insert] at h1
  have h2 := hc k v hv
  calc
    _ = (∑ a, c a * (M.star t a v * M.field a u)) - (∑ a, c a * M.star t a v) * r := by
      rw [Finset.sum_mul,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h1,h2]; ring

end SBM
end Visibility
