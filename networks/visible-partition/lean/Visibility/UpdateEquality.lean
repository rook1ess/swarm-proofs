module
public import Visibility.StrictUpdate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

variable {L : Type*} [Fintype L] {k : ℕ} {μ ν : Law L}

theorem tensor_eq (μ ν : Law L) {f : Children L (k+1) → ℝ} (hf : Continuous f)
    (he : ∀ i (v : Children L k), (∫ u, f (insertChild i u v) ∂μ.toMeasure) =
      ∫ u, f (insertChild i u v) ∂ν.toMeasure) :
    ∫ z, f z ∂draws μ (k+1) = ∫ z, f z ∂draws ν (k+1) := by
  let A := fun _ : Fin (k+1) => μ
  let B := fun _ : Fin (k+1) => ν
  let K := mixChild A B
  have h (s : Finset (Fin (k+1))) :
      (∫ z, f z ∂independent A) = ∫ z, f z ∂independent (K s) := by
    induction s using Finset.induction_on with
    | empty => rw [show K ∅ = A by funext j; simp [K,mixChild]]
    | @insert i s hi ih =>
      have hr : K (insert i s) ∘ i.succAbove = K s ∘ i.succAbove := child_rest A B s i
      rw [ih,separate_child (K s) i hf,separate_child (K (insert i s)) i hf,hr]
      exact integral_congr_ae <| Eventually.of_forall fun v => by
        simp only [K,mixChild,A,B,hi,Finset.mem_insert_self,↓reduceIte,he i v]
  rw [show draws ν (k+1) = independent (K Finset.univ) by
    rw [show K Finset.univ = B by funext i; simp [K,mixChild]]; rfl]
  exact h _

namespace SBM
variable (M : SBM L) {t : ℝ}

theorem child_equal (h : Astra.Refines μ ν) (he : (M.gram t).SquareZero μ ν)
    {f : Msg L → ℝ} (hf : Continuous f) (i : Fin (k+1)) (v : Children L k) :
    ∫ y, M.test t f (insertChild i y v) ∂μ.toMeasure =
      ∫ y, M.test t f (insertChild i y v) ∂ν.toMeasure := by
  have : Nonempty L := M.inhabited
  let a := fun y => insertChild i y v
  have hc : Continuous a := by
    apply continuous_pi
    intro j
    refine Fin.succAboveCases i ?_ (fun j => ?_) j
    · simp only [a,insertChild,Fin.insertNth_apply_same]
      exact continuous_id
    · simp only [a,insertChild,Fin.insertNth_apply_succAbove]
      exact continuous_const
  let A := fun z y => M.mass t (a y) * f (M.root t (a z))
  apply joined_eq h ((M.test_cont t hf).comp hc) (A := A)
  · exact ((M.mass_cont t).comp (hc.comp continuous_snd)).mul
      (hf.comp ((M.root_cont t).comp (hc.comp continuous_fst)))
  · intro z
    let d := fun _ : L => f (M.root t (a z))
    refine ⟨fun b => ∑ j, d j * M.star t j v * M.kernel j b,?_⟩
    funext y
    rw [M.test_linear,test,show linearTest d _ = _ from linear_const _ _]
  · exact fun _ => rfl
  · intro z y hj
    obtain ⟨r,hr,hrat⟩ := M.gram_ratio t h he hj
    have hs (j) : M.star t j (a y) = r * M.star t j (a z) := by
      unfold a
      rw [star_insert,star_insert,hrat]
      ring
    have hm : M.mass t (a y) = r * M.mass t (a z) := by
      simp only [mass,hs,Finset.mul_sum]
    have hx : M.root t (a y) = M.root t (a z) := by
      apply Subtype.ext
      funext j
      change M.star t j (a y) / M.mass t (a y) = M.star t j (a z) / M.mass t (a z)
      rw [hs,hm,mul_div_mul_left _ _ hr.ne']
    change M.mass t (a y) * f (M.root t (a y)) = A z y
    rw [hx]

theorem update_equal (ht : 0 < t) (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (h : Astra.Refines μ ν) (he : (M.gram t).SquareZero μ ν) :
    M.updateLaw ht.le hm = M.updateLaw ht.le hn := by
  have eq (f : Msg L → ℝ) (hf : Supported f) :
      (∫ u, f u ∂M.BP t μ) = ∫ u, f u ∂M.BP t ν := by
    have hs := (M.series ht.le hm hf.1).sum
    apply hs.unique
    apply ((M.series ht.le hn hf.1).sum).congr_fun
    intro k
    apply congrArg (pois t k * ·)
    cases k with
    | zero =>
      have hz : draws μ 0 = draws ν 0 := by
        unfold draws
        congr 1
        funext j
        exact Fin.elim0 j
      rw [hz]
    | succ k => exact tensor_eq μ ν (M.test_cont _ hf.1) (M.child_equal h he hf.1)
  exact Astra.Refines.antisymm (fun f hf => (eq f hf).le) (fun f hf => (eq f hf).ge)

theorem anchored_eq (ht : 0 < t) (hm : M.Fixed t μ) (hn : M.HasPrior ν)
    (h₁ : Astra.Refines μ ν) {ξ : Law L} (h₂ : Astra.Refines ν ξ) (hu : M.updateLaw ht.le hn = ξ)
    (he : M.SquareZero μ ξ) : μ = ξ := by
  have hu' : M.updateLaw ht.le hm.1 = μ := ProbabilityMeasure.toMeasure_injective hm.2
  refine hu'.symm.trans ((M.update_equal ht hm.1 hn h₁ (M.square_gram ht hm.1 hn h₁ ?_)).trans hu)
  rw [hu,hu']
  unfold SquareZero at he
  apply le_antisymm _ (M.polarize h₁ (h₁.trans h₂))
  linarith [M.polarize h₂ (h₁.trans h₂)]

/-- Ordered fixed points can have a zero mixed gap only when identical. -/
theorem ordered_equal (ht : 0 < t) (hm : M.Fixed t μ) (hn : M.Fixed t ν)
    (h : Astra.Refines μ ν) (he : M.SquareZero μ ν) : μ = ν :=
  M.anchored_eq ht hm hn.1 h (.refl _) (ProbabilityMeasure.toMeasure_injective hn.2) he

theorem ordered_H_eq (ht : 0 < t) (hm : M.Fixed t μ) (hn : M.Fixed t ν)
    (h : Astra.Refines μ ν) (he : M.H μ = M.H ν) : μ = ν := by
  apply M.ordered_equal ht hm hn h
  rw [M.H_coupling,M.H_coupling] at he
  unfold SquareZero
  linarith [M.coupling_mono h μ,M.coupling_mono h ν,M.coupling_comm ν μ]

end SBM
end Visibility
