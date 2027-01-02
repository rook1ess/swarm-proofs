module
public import Visibility.RankOneUpdate
public import Visibility.FlatInformation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology


namespace SBM
open Ordered
universe u v
variable {L : Type u} {C : Type v} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {t : ℝ} (h : ¬ Rich M)

theorem split_rich (hs : t ∈ Splits M.leftRel) : Rich M :=
  by_contra fun h => by rw [(M.rank_one_splits h).1] at hs;exact hs

theorem self_bounded (ht : 0 < t) : BoundedKL (observe M t) (observe M t) := by
  obtain ⟨b,_,hu⟩ := M.bound
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [small_eventually ht (le_max_left 1 b)] with n hn
  have hp : ∀ g, 0 < (observe M t n).weight g :=
    fun g => expect_pos _ fun x =>
      M.graph_positive hn.2 (fun i j => (hu i j).trans (le_max_right _ _)) x g
  refine ⟨hp,hp,?_⟩
  simp only [Pin.KL,div_self (hp _).ne',Real.log_one,expect_const,le_refl]

theorem twins_information (ht : 0 < t) (he : M.Twins π) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  have he' : observe M t = observe (M.quotient π) t := funext (M.twins_law π he t)
  rw [← he']
  exact ⟨M.self_bounded ht,M.self_bounded ht,fun _ => Iff.rfl⟩

include h

omit [Fintype C] [DecidableEq C] in
theorem rank_one_classes (hl : M.Classes π (M.leftLaw t).val) :
    M.ByDegree π ∧ M.Twins π := by
  have hc : M.ByDegree π := by
    intro a b
    change π.val a = π.val b ↔ (Setoid.ker M.degree).r a b
    rw [← (M.rank_one_relations h t).1]
    exact hl _ _
  exact ⟨hc,M.by_degree_twins π (M.rank_one_twins h) hc⟩

theorem rank_one_information (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    (∀ s n, M.law n s = (M.quotient π).law n s) ∧
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) :=
  ⟨M.twins_law π (M.rank_one_classes π h hl).2,
    M.twins_information π ht (M.rank_one_classes π h hl).2⟩

theorem rank_one_parameter {D : Type u} [Fintype D] [DecidableEq D] (ρ : Grouping L D)
    {Y : Type*} [MetricSpace Y] {F : Parameter.{u} Y}
    (hc : Estimable F) (ht : 0 < t) (hl : M.Classes ρ (M.leftLaw t).val) :
    F L M t = F D (M.quotient ρ) t :=
  hc.same ht ht (M.rank_one_information ρ h ht hl).2.2.2.forward

theorem rank_one_visibility (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val) :
    M.Classes π (M.rightLaw t).val ∧
    ∀ f : L → ℝ, (M.High t f ↔ M.Signal π f) ∧ (M.Mean t f ↔ M.Signal π f) ∧
      (M.Invisible t f ↔ ¬ M.Signal π f) := by
  obtain ⟨h₁,h₂⟩ := M.rank_one_relations h t
  exact ⟨M.degree_classes π (M.rank_one_classes π h hl).1 (M.rank_one_twins h)
    (M.rightLaw t).property,M.equal_recovery π ht hl (h₁.trans h₂.symm)⟩

theorem rank_one_pair [DecidableEq L] (ht : 0 < t) (a b : L) :
    M.Separates t a b ↔ M.degree a ≠ M.degree b := by
  have hs : t ∉ Splits M.leftRel := fun hs => h (M.split_rich hs)
  rw [M.regular_pair ht hs,(M.rank_one_relations h t).1]
  rfl

end SBM
end Visibility
