module
public import Visibility.Projection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]

theorem supported_sq (c : L → ℝ) :
    Supported (fun v => (linearTest c v)^2) := by
  refine ⟨(linear_cont c).pow 2,fun u => ?_⟩
  let z := linearTest c u
  refine ⟨fun a => (2*z) * c a + (-(z^2)),?_,?_⟩
  · rw [linear_combo]; unfold z; ring
  · intro v
    rw [linear_combo]
    nlinarith [sq_nonneg (z - linearTest c v)]

theorem null_mono {μ ν : Law L} (h : Astra.Refines μ ν) {f : L → ℝ}
    (hn : NullDir ν f) : NullDir μ f := by
  rw [NullDir,kills_iff (linear_cont _)] at hn ⊢
  exact le_antisymm ((h _ (supported_sq f)).trans_eq hn)
    (integral_nonneg fun _ => sq_nonneg _)

namespace SBM
variable (M : SBM L) (π : Grouping L C) {μ ν : Law L} {t : ℝ}

theorem same_null (a b : L) :
    M.Same μ a b ↔ NullDir μ (fun i => M.kernel a i - M.kernel b i) := by
  simp only [Same,NullDir,Kills,field,linearTest,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]

theorem same_mono (h : Astra.Refines μ ν) {a b : L} (he : M.Same ν a b) : M.Same μ a b := by
  rw [M.same_null] at he ⊢
  exact null_mono h he

omit [Fintype C] [DecidableEq C] in
theorem collapse_mono (h : Astra.Refines μ ν) (he : M.Collapses π ν) : M.Collapses π μ :=
  fun a b e => M.same_mono h (he a b e)

/-- A separate scalar on the variational side. Identifying it with the
right derivative is a further statement. -/
def topH (t : ℝ) := sSup (M.H '' {μ : Law L | M.Maximizes t μ})
def Top (t : ℝ) (μ : Law L) := M.Maximizes t μ ∧ M.H μ = M.topH t

theorem le_topH (ht : 0 ≤ t) (h : M.Maximizes t μ) : M.H μ ≤ M.topH t :=
  le_csSup ((M.maximizers_compact ht).image M.H_cont).bddAbove ⟨μ,h,rfl⟩

theorem top_exists (ht : 0 ≤ t) : ∃ μ, M.Top t μ := by
  obtain ⟨μ,hμ⟩ := M.attained ht
  exact ((M.maximizers_compact ht).image M.H_cont).sSup_mem ⟨_,μ,hμ,rfl⟩

theorem topH_compare (he : M.Equitable π) (ht : 0 ≤ t)
    (hv : (M.quotient π).F t = M.F t) : (M.quotient π).topH t ≤ M.topH t := by
  obtain ⟨ν,⟨hf,hp⟩,hH⟩ := (M.quotient π).top_exists ht
  rw [← hH, ← M.lift_H π he]
  exact M.le_topH ht ⟨(M.lift_fixed_iff π he ht hf.1).mpr hf,
    (M.lift_potential π he _ _).trans (hp.trans hv)⟩

theorem value_top_test (ht : 0 < t) (he : M.Equitable π) :
    ((M.quotient π).F t = M.F t ∧ (M.quotient π).topH t = M.topH t) ↔
      ∃ μ : Law L, M.Top t μ ∧ M.Collapses π μ := by
  constructor
  · rintro ⟨hv,hd⟩
    obtain ⟨ν,⟨hf,hp⟩,hH⟩ := (M.quotient π).top_exists ht.le
    refine ⟨M.liftLaw π ν,⟨⟨(M.lift_fixed_iff π he ht.le hf.1).mpr hf,?_⟩,?_⟩,
      M.lift_collapses π he ν⟩
    · rw [M.lift_potential π he,hp,hv]
    · rw [M.lift_H π he,hH,hd]
  · rintro ⟨μ,⟨hm,hH⟩,hp⟩
    have hv := (M.value_test π ht he).mpr ⟨μ,hm,hp⟩
    refine ⟨hv,le_antisymm (M.topH_compare π he ht.le hv) ?_⟩
    have hν := M.projection_prior π hm.1.1
    have hr := M.reconstruct π ht hm.1 hp
    have hq : (M.quotient π).Maximizes t (projection π μ) := by
      rw [Maximizes,← M.lift_fixed_iff π he ht.le hν,← M.lift_potential π he,hr,hv]
      exact hm
    have hh := (M.quotient π).le_topH ht.le hq
    rw [← M.lift_H π he,hr,hH] at hh
    exact hh

/-- If the maximizing set has a least element in convex order, the left
scalar test is exactly containment in its indistinguishability relation. -/
theorem value_of_least (ht : 0 < t) (he : M.Equitable π) (hm : M.Maximizes t μ)
    (hl : ∀ ν, M.Maximizes t ν → Astra.Refines μ ν) :
    (M.quotient π).F t = M.F t ↔ M.Collapses π μ := by
  rw [M.value_test π ht he]
  exact ⟨fun ⟨ν,hν,hc⟩ => M.collapse_mono π (hl ν hν) hc,fun hc => ⟨μ,hm,hc⟩⟩

theorem value_top_of_unique (ht : 0 < t) (he : M.Equitable π) (hm : M.Top t μ)
    (hu : ∀ ν, M.Top t ν → ν = μ) :
    ((M.quotient π).F t = M.F t ∧ (M.quotient π).topH t = M.topH t) ↔
      M.Collapses π μ := by
  rw [M.value_top_test π ht he]
  exact ⟨fun ⟨ν,hν,hc⟩ => hu ν hν ▸ hc, fun hc => ⟨μ,hm,hc⟩⟩

end SBM
end Visibility
