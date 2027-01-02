module
public import Visibility.Gram

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t : ℝ} {μ ν ξ η : Law L}

theorem single_integral (μ : Law L) {F : Children L 1 → ℝ} (hc : Continuous F) :
    ∫ v, F v ∂draws μ 1 = ∫ y, F (single y) ∂μ.toMeasure := by
  have eq (y : Msg L) (v : Children L 0) : Fin.cons (α := fun _ => Msg L) y v = single y := by
    funext i
    rw [show i = 0 by omega]
    simp [single]
  rw [draws_cons μ 0 hc]
  simp [eq]

/-- Vanishing of the mixed ordered increment survives restriction to
the one-child event, which has positive weight at every positive density. -/
theorem square_gram (ht : 0 < t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (h : Astra.Refines μ ν)
    (he : M.coupling (M.updateLaw ht.le hn) ν - M.coupling (M.updateLaw ht.le hn) μ =
      M.coupling (M.updateLaw ht.le hm) ν - M.coupling (M.updateLaw ht.le hm) μ) :
    (M.gram t).SquareZero μ ν := by
  let D := fun u => M.probe ν u - M.probe μ u
  have hs : Supported D := M.probe_diff_supported h
  have heq : ∫ u, D u ∂M.BP t ν = ∫ u, D u ∂M.BP t μ := by
    change ∫ u, D u ∂(M.updateLaw ht.le hn).toMeasure =
      ∫ u, D u ∂(M.updateLaw ht.le hm).toMeasure
    unfold D
    rw [integral_sub (compact_int (M.probe_cont ν)) (compact_int (M.probe_cont μ)),
      integral_sub (compact_int (M.probe_cont ν)) (compact_int (M.probe_cont μ))]
    exact he
  have hsum := ((M.series ht.le hn hs.1).sum).sub (M.series ht.le hm hs.1).sum
  rw [heq,sub_self] at hsum
  have hpos (k : ℕ) :
      0 ≤ pois t k * (∫ v, M.test t D v ∂draws ν k) -
        pois t k * (∫ v, M.test t D v ∂draws μ k) :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (M.test_order (m := fun _ : Fin k => μ) (p := fun _ => ν) (fun _ => h) t hs)
      (pois_nonneg ht.le _))
  have hz := le_antisymm ((hsum.summable.le_tsum 1 (fun k _ => hpos k)).trans_eq
    hsum.tsum_eq) (hpos 1)
  have hp : 0 < pois t 1 := by unfold pois; positivity
  have hh := mul_left_cancel₀ hp.ne' (sub_eq_zero.mp hz)
  rw [single_integral _ (M.test_cont t hs.1),single_integral _ (M.test_cont t hs.1)] at hh
  simp only [D,← M.gram_gap t hm hn] at hh
  rw [integral_sub (compact_int ((M.gram t).probe_cont ν)) (compact_int ((M.gram t).probe_cont μ)),
    integral_sub (compact_int ((M.gram t).probe_cont ν)) (compact_int ((M.gram t).probe_cont μ))] at hh
  exact hh

theorem ordered_square_same (ht : 0 < t) (hm : M.Fixed t μ) (hn : M.Fixed t ν)
    (h : Astra.Refines μ ν) (he : M.SquareZero μ ν) {a b : L} (hab : M.Same μ a b) :
    M.Same ν a b := by
  refine M.gram_same t h (M.square_gram ht hm.1 hn.1 h ?_) hab
  rw [show M.updateLaw ht.le hm.1 = μ from ProbabilityMeasure.toMeasure_injective hm.2,
    show M.updateLaw ht.le hn.1 = ν from ProbabilityMeasure.toMeasure_injective hn.2]
  exact he

theorem anchored_same (ht : 0 < t) (hm : M.Fixed t μ) (hn : M.HasPrior ν)
    (h₁ : Astra.Refines μ ν) (h₂ : Astra.Refines ν ξ) (hu : M.updateLaw ht.le hn = ξ)
    (he : M.SquareZero μ ξ) {a b : L} (hab : M.Same μ a b) :
    M.Same ν a b := by
  refine M.gram_same t h₁ (M.square_gram ht hm.1 hn h₁ ?_) hab
  rw [hu,show M.updateLaw ht.le hm.1 = μ from ProbabilityMeasure.toMeasure_injective hm.2]
  unfold SquareZero at he
  apply le_antisymm _ (M.polarize h₁ (h₁.trans h₂))
  linarith [M.polarize h₂ (h₁.trans h₂)]

end SBM
end Visibility
