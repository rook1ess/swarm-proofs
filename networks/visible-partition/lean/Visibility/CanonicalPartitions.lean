module
public import Visibility.CanonicalRight

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {s t : ℝ}

@[instance_reducible] def leftRel (t : ℝ) := M.relation (M.leftLaw t).val
@[instance_reducible] def nowRel (t : ℝ) := M.relation (M.rightLaw t).val

def byDerivative (t : ℝ) : Candidates L := fun _ ρ =>
  M.Equitable ρ ∧ (M.quotient ρ).F t = M.F t ∧ (M.quotient ρ).rightSlope t = M.rightSlope t

theorem left_test (ht : 0 < t) (he : M.Equitable π) :
    (M.quotient π).F t = M.F t ↔ ∀ a b, π.val a = π.val b → (M.leftRel t).r a b :=
  M.value_of_least π ht he (M.left_max ht) (M.left_least ht)

theorem now_test (ht : 0 < t) (he : M.Equitable π) :
    ((M.quotient π).F t = M.F t ∧ (M.quotient π).rightSlope t = M.rightSlope t) ↔
      ∀ a b, π.val a = π.val b → (M.nowRel t).r a b := by
  rw [M.slope_formula ht,(M.quotient π).slope_formula ht]
  exact M.value_top_of_unique π ht he (M.right_top ht) (M.top_unique ht)

theorem coarsest_left (ht : 0 < t) : Coarsest (M.byValue t) (M.leftRel t) := by
  apply M.coarsest_of_test ht (M.left_max ht).1
  exact fun m ρ => and_congr_right fun he => M.left_test ρ ht he

theorem coarsest_now (ht : 0 < t) : Coarsest (M.byDerivative t) (M.nowRel t) := by
  apply M.coarsest_of_test ht (M.right_max ht).1
  exact fun m ρ => and_congr_right fun he => M.now_test ρ ht he

theorem left_now (ht : 0 < t) : M.nowRel t ≤ M.leftRel t :=
  fun _ _ => M.same_mono (M.left_right ht)

theorem now_left (hs : 0 < s) (hst : s < t) : M.leftRel t ≤ M.nowRel s :=
  fun _ _ => M.same_mono (M.right_left hs hst)

theorem left_refines : Increasing M.leftRel :=
  fun _ _ hs hst _ _ => M.same_mono (M.left_increasing hs hst)

theorem now_refines : Increasing M.nowRel :=
  fun _ _ hs hst _ _ => M.same_mono (M.right_increasing hs hst)

theorem same_splits : Splits M.leftRel = Splits M.nowRel := by
  ext t
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun s u hs hst htu he => ?_⟩
    obtain ⟨v,hsv,hvt⟩ := exists_between hst
    apply h v u (hs.trans hsv) hvt htu
    apply le_antisymm
    · exact (M.now_left hs hsv).trans (he.le.trans (M.left_now (ht.trans htu)))
    · exact fun a b => M.left_refines _ _ (hs.trans hsv) (hvt.trans htu) a b
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun s u hs hst htu he => ?_⟩
    obtain ⟨v,htv,hvu⟩ := exists_between htu
    apply h s v hs hst htv
    apply le_antisymm
    · exact (M.left_now hs).trans (he.le.trans (M.now_left (ht.trans htv) hvu))
    · exact fun a b => M.now_refines _ _ hs (hst.trans htv) a b

theorem different_split (ht : 0 < t) (hne : M.leftRel t ≠ M.nowRel t) :
    t ∈ Splits M.leftRel := by
  refine ⟨ht,fun s u hs hst htu he => hne (le_antisymm ?_ (M.left_now ht))⟩
  exact (show M.leftRel t ≤ M.leftRel s from fun a b => M.left_refines s t hs hst a b).trans
    (he.le.trans (M.now_left ht htu))

theorem left_stable (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ s < t ∧ ∀ u, s < u → u < t →
      M.leftRel u = M.leftRel t ∧ M.nowRel u = M.leftRel t := by
  have hg : ∀ᶠ s in (leftU t : Filter ℝ),
      ∀ a b, M.Same (M.candidate s).val a b → (M.leftRel t).r a b := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    by_cases h : (M.leftRel t).r a b
    · exact Eventually.of_forall fun _ _ => h
    let g := fun u => (M.field a u - M.field b u)^2
    have hc : Continuous g := ((M.field_cont a).sub (M.field_cont b)).pow 2
    have hu : Tendsto (fun s => ∫ u, g u ∂(M.candidate s).val.toMeasure)
        (leftU t : Filter ℝ) (𝓝 (∫ u, g u ∂(M.leftLaw t).val.toMeasure)) :=
      (law_cont hc).continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp
        (M.left_limit t))
    have hn : (∫ u, g u ∂(M.leftLaw t).val.toMeasure) ≠ 0 :=
      fun he => h ((M.same_iff _ _).mpr he)
    filter_upwards [hu.eventually (isOpen_ne.mem_nhds hn)] with s hs
    exact fun hs' => False.elim (hs ((M.same_iff _ _).mp hs'))
  obtain ⟨s,hs,hst,h⟩ := ((show ∀ᶠ s in (leftU t : Filter ℝ), 0 < s from
    left_near t (lt_mem_nhds ht)).and ((left_lt t).and hg)).exists
  refine ⟨s,hs,hst,fun u hsu hut => ?_⟩
  have hu := hs.trans hsu
  have hu' := (M.candidate_spec hs).2 _ hsu _ (M.left_max hu)
  have hle : M.leftRel u ≤ M.leftRel t := fun a b he => h a b (M.same_mono hu' he)
  exact ⟨le_antisymm hle (fun a b => M.left_refines u t hu hut a b),
    le_antisymm ((M.left_now hu).trans hle) (M.now_left hu hut)⟩

/-- Both variational partitions, with the actual right derivative, including
their behavior at transitions and the common bound on all split densities. -/
theorem variational_partitions (ht : 0 < t) :
    (∃! R, Coarsest (M.byValue t) R) ∧
    (∃! R, Coarsest (M.byDerivative t) R) ∧
    Coarsest (M.byValue t) (M.leftRel t) ∧ Coarsest (M.byDerivative t) (M.nowRel t) ∧
    M.nowRel t ≤ M.leftRel t ∧ Increasing M.leftRel ∧ Increasing M.nowRel ∧
    Splits M.leftRel = Splits M.nowRel ∧ (Splits M.leftRel).Finite ∧
    (Splits M.leftRel).ncard ≤ Fintype.card L - 1 := by
  have : Nonempty L := M.inhabited
  exact ⟨M.left_unique ht,⟨_,M.coarsest_now ht,fun _ h => coarsest_unique h (M.coarsest_now ht)⟩,
    M.coarsest_left ht,M.coarsest_now ht,M.left_now ht,M.left_refines,M.now_refines,
    M.same_splits,split_bound M.left_refines⟩

end SBM
end Visibility
