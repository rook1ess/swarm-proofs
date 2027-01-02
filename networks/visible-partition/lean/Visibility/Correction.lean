module
public import Visibility.Polarization

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ} {μ : Law L} {k : ℕ}

theorem mass_insert (i : Fin (k+1)) (u : Msg L) (v : Children L k) :
    M.mass t (insertChild i u v) = M.mass t v * M.link (M.root t v) u := by
  rw [link,Finset.mul_sum]
  unfold mass
  apply Finset.sum_congr rfl
  intro a _
  rw [star_insert,← mul_assoc]
  exact congrArg (· * M.field a u) (M.root_weight t v a).symm

theorem link_mean (hm : M.HasPrior μ) (u : Msg L) :
    ∫ v, M.link u v ∂μ.toMeasure = linearTest M.degree u := by
  unfold link
  rw [integral_finsetSum _ (f := fun a v => u.val a * M.field a v)
    (fun a _ => (compact_int (M.field_cont _)).const_mul _)]
  simp only [integral_const_mul,M.field_mean hm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Compensator in the one-child increment. It does not depend on the law
of the inserted child provided the barycentre is the prescribed prior. -/
def drift (t : ℝ) (v : Children L k) :=
  M.mass t v * Real.log (M.mass t v) * (linearTest M.degree (M.root t v)-1)

def baseSite (t : ℝ) (v : Children L k) := Λ (M.mass t v) + M.drift t v

theorem drift_cont (t : ℝ) : Continuous (M.drift (k := k) t) :=
  ((M.mass_cont _).mul ((M.mass_cont _).log fun v => (M.mass_pos _ v).ne')).mul
    (((linear_cont _).comp (M.root_cont _)).sub continuous_const)

theorem baseSite_cont (t : ℝ) : Continuous (M.baseSite (k := k) t) :=
  (M.lambda_mass_cont _).add (M.drift_cont _)

theorem site_increment (t : ℝ) (hm : M.HasPrior μ) (i : Fin (k+1)) (v : Children L k) :
    (∫ u : Msg L, Λ (M.mass t (insertChild i u v)) ∂μ.toMeasure) =
      M.baseSite t v + M.test t (M.probe μ) v := by
  simp only [M.mass_insert,Λ_mul (M.mass_pos _ _) (M.link_pos _ _)]
  have h₀ : Integrable (fun u => Λ (M.link (M.root t v) u)) μ.toMeasure :=
    compact_int (M.log_link_cont _)
  have h₁ : Integrable (fun u => M.link (M.root t v) u - 1) μ.toMeasure :=
    (compact_int (M.link_cont_right _)).sub (integrable_const _)
  have h₂ : Integrable (fun u => Λ (M.mass t v) + M.mass t v * Λ (M.link (M.root t v) u))
      μ.toMeasure := (integrable_const _).add (h₀.const_mul _)
  rw [integral_add h₂ (h₁.const_mul _),integral_add (integrable_const _) (h₀.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (compact_int (M.link_cont_right _))
      (integrable_const _), M.link_mean hm]
  simp only [integral_const,probReal_univ,one_smul,baseSite,drift,test,probe]
  ring

def mixedBase (t : ℝ) (m : Fin k → Law L) := ∫ z, M.baseSite t z ∂independent m
def mixedSite (t : ℝ) (m : Fin k → Law L) := ∫ z, Λ (M.mass t z) ∂independent m
def testedMean (t : ℝ) (m : Fin k → Law L) (ν : Law L) :=
  ∫ z, M.test t (M.probe ν) z ∂independent m

def marginalSite (t : ℝ) (μ ν : Law L) (k : ℕ) := M.testedMean t (fun _ : Fin k => μ) ν

theorem mixed_insert (t : ℝ) (m : Fin (k+1) → Law L) (i : Fin (k+1)) (h : M.HasPrior (m i)) :
    M.mixedSite t m = M.mixedBase t (m ∘ i.succAbove) +
      M.testedMean t (m ∘ i.succAbove) (m i) := by
  unfold mixedSite mixedBase testedMean
  rw [separate_child m i (M.lambda_mass_cont t)]
  simp only [M.site_increment t h]
  exact integral_add (compact_int (M.baseSite_cont t))
    (compact_int (M.test_cont t (M.probe_cont (m i))))

theorem marginal_sum (ht : 0 ≤ t) (hm : M.HasPrior μ) (ν : Law L) :
    HasSum (fun k => pois t k * M.marginalSite t μ ν k)
      (M.coupling (M.updateLaw ht hm) ν) :=
  (M.series ht hm (M.probe_cont ν)).sum

theorem site_zero (t : ℝ) (μ ν : Law L) : M.site t μ 0 = M.site t ν 0 := by
  have he : draws μ 0 = draws ν 0 := by
    unfold draws
    congr 1
    funext i
    exact Fin.elim0 i
  rw [site,site,he]

end SBM
end Visibility
