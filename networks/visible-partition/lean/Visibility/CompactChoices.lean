module
public import Visibility.FiniteAtoms
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-- On compact sets a strictly positive certificate can be taken from a
finite list, with one common margin against all hidden states. -/
theorem compact_choices {X Y J : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (hs : IsCompact S) (ht : IsCompact T)
    (g : X → J → Y → ℝ) (hg : ∀ j, Continuous (fun z : X × Y => g z.1 j z.2))
    (h : ∀ x ∈ S, ∃ j, ∀ y ∈ T, 0 < g x j y) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ F : Finset J, ∀ x ∈ S, ∃ j ∈ F, ∀ y ∈ T, δ ≤ g x j y := by
  classical
  have hl (x : S) : ∃ j, ∃ d : ℝ, 0 < d ∧ ∀ y ∈ T, d < g x.val j y := by
    obtain ⟨j,hj⟩ := h _ x.property
    by_cases he : T.Nonempty
    · have hc : Continuous (g x.val j) := (hg j).comp (continuous_const.prodMk continuous_id)
      obtain ⟨y,hy,hmin⟩ := ht.exists_isMinOn he hc.continuousOn
      exact ⟨j,_,half_pos (hj y hy),fun _ hz => (half_lt_self (hj y hy)).trans_le (hmin hz)⟩
    · exact ⟨j,1,one_pos,fun y hy => (he ⟨y,hy⟩).elim⟩
  choose j d hd hb using hl
  let bad := fun x => (S ×ˢ T) ∩ {z | g z.1 (j x) z.2 ≤ d x}
  let U := fun x => (Prod.fst '' bad x)ᶜ
  have ho (x) : IsOpen (U x) :=
    (((hs.prod ht).inter_right (isClosed_le (hg (j x)) continuous_const)).image
      continuous_fst).isClosed.isOpen_compl
  have hu : S ⊆ ⋃ x, U x := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    rintro ⟨⟨x',y⟩,⟨⟨_,hy⟩,hle⟩,he⟩
    change x' = x at he
    subst x'
    exact (hb ⟨x,hx⟩ y hy).not_ge hle
  obtain ⟨F,hF⟩ := hs.elim_finite_subcover U ho hu
  have he : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ F, δ < d x :=
    F.eventually_all.mpr fun x _ => eventually_lt_nhds (hd x)
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h'⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,F.image j,fun x hx => ?_⟩
  obtain ⟨a,ha,hu'⟩ := Set.mem_iUnion₂.mp (hF hx)
  refine ⟨j a,Finset.mem_image_of_mem j ha,fun y hy => (h' a ha).le.trans ?_⟩
  exact le_of_not_ge fun hg' => hu' ⟨(x,y),⟨⟨hx,hy⟩,hg'⟩,rfl⟩

end Visibility
