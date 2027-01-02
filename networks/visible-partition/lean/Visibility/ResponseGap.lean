module
public import Visibility.CompactChoices
public import Visibility.CanonicalPartitions
public import Visibility.LinearResponse

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory ScoreTest

abbrev Mark (L : Type*) := {c : L → ℝ // ∀ i, c i ∈ Set.Icc (0:ℝ) 1}

namespace SBM
variable {L C : Type*} [Fintype L] (M : SBM L) (π : Grouping L C)

def gapVector (μ : Law L) (p : L × L) (i : L) :=
  ∫ u, (M.field p.1 u - M.field p.2 u) * u.val i ∂μ.toMeasure

theorem gap_combine (μ : Law L) (p : L × L) (c : L → ℝ) :
    combine (M.gapVector μ p) c = M.response c μ p.1 - M.response c μ p.2 := by
  let h := fun u => M.field p.1 u - M.field p.2 u
  have hh : Continuous h := (M.field_cont _).sub (M.field_cont _)
  unfold combine gapVector response
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ (f := fun i u => h u * u.val i * c i)
    (fun i _ => compact_int ((hh.mul (coord_cont i)).mul continuous_const)),
    ← integral_sub (f := fun u => M.field p.1 u * linearTest c u)
      (g := fun u => M.field p.2 u * linearTest c u) (compact_int ((M.field_cont p.1).mul (linear_cont c)))
      (compact_int ((M.field_cont p.2).mul (linear_cont c)))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← sub_mul,linearTest,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold h; ring

theorem gap_coordinate (μ : Law L) (p : L × L) (hs : ¬ M.Same μ p.1 p.2) :
    ∃ i, M.gapVector μ p i ≠ 0 := by
  by_contra! h
  apply hs
  rw [same_iff]
  let c := fun i => M.kernel p.1 i - M.kernel p.2 i
  have he : M.response c μ p.1 - M.response c μ p.2 = 0 := by
    rw [← gap_combine]
    simp [combine,h]
  rw [response,response,← integral_sub (f := fun u => M.field p.1 u * linearTest c u)
      (g := fun u => M.field p.2 u * linearTest c u) (compact_int ((M.field_cont p.1).mul (linear_cont c)))
    (compact_int ((M.field_cont p.2).mul (linear_cont c)))] at he
  apply Eq.trans _ he
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← sub_mul,sq]
  simp only [field,linearTest,c,sub_mul,Finset.sum_sub_distrib]

theorem response_cont (c : L → ℝ) (a : L) :
    Continuous (fun μ => M.response c μ a) :=
  law_cont ((M.field_cont a).mul (linear_cont _))

def cross (π : Grouping L C) (p : L × L) := π.val p.1 ≠ π.val p.2

theorem response_gap {μ : Law L} (hc : M.Classes π μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ F : Finset (Mark L), ∀ x : M.Domain, Astra.Refines μ x.val →
      ∃ c ∈ F, ∀ p, cross π p → δ ≤ |M.response c.val x.val p.1 - M.response c.val x.val p.2| := by
  classical
  let : TopologicalSpace (L × L) := ⊥
  let : DiscreteTopology (L × L) := ⟨rfl⟩
  let S := {x : M.Domain | Astra.Refines μ x.val}
  let T := {p | cross π p}
  let g := fun (x : M.Domain) (c : Mark L) (p : L × L) =>
    |M.response c.val x.val p.1 - M.response c.val x.val p.2|
  have hs : IsCompact S := by
    have he : S = ⋂ f, ⋂ _ : Supported f,
        {x : M.Domain | (∫ u, f u ∂μ.toMeasure) ≤ ∫ u, f u ∂x.val.toMeasure} := by
      ext x; simp [S,Astra.Refines]
    rw [he]
    exact (isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_le continuous_const
      ((law_cont hf.1).comp continuous_subtype_val)).isCompact
  have ht : IsCompact T := (Set.toFinite T).isCompact
  apply compact_choices hs ht g
  · intro c
    apply continuous_prod_of_discrete_right.mpr
    intro p
    exact (((M.response_cont c.val p.1).sub (M.response_cont c.val p.2)).abs).comp
      continuous_subtype_val
  · intro x hx
    have he (p) (hp : p ∈ T) : ∃ i, M.gapVector x.val p i ≠ 0 :=
      M.gap_coordinate x.val p (fun h => hp ((hc _ _).mpr (M.same_mono hx h)))
    obtain ⟨c,hc',h⟩ := combine_ne (Set.toFinite T).toFinset (M.gapVector x.val)
      (fun p hp => he p (by simpa [T] using hp))
    refine ⟨⟨c,hc'⟩,fun p hp => abs_pos.mpr ?_⟩
    change M.response c x.val p.1 - M.response c x.val p.2 ≠ 0
    rw [← gap_combine]
    exact h p (by simpa [T] using hp)

end SBM
end Visibility
