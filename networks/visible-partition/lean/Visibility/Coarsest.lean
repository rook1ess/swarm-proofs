module
public import Visibility.TwoTests

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory
namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {μ : Law L} {t : ℝ}

/-- Groupings are compared as relations, forgetting all class names. -/
def relation (μ : Law L) : Setoid L where
  r := M.Same μ
  iseqv := ⟨fun _ _ _ => rfl,fun h _ hv => (h _ hv).symm,
    fun h g _ hv => (h _ hv).trans (g _ hv)⟩

theorem classes_exist (μ : Law L) : ∃ m : ℕ, ∃ π : Grouping L (Fin m), M.Classes π μ := by
  let r := M.relation μ
  let q := Quotient.mk r
  have hq : Function.Surjective q := Quotient.mk_surjective
  have : Finite (Quotient r) := Finite.of_surjective q hq
  let _ := Fintype.ofFinite (Quotient r)
  let e := Fintype.equivFin (Quotient r)
  exact ⟨_,⟨e ∘ q,e.surjective.comp hq⟩,fun _ _ => e.injective.eq_iff.trans Quotient.eq⟩

theorem classes_distinct (ht : 0 < t) (hm : M.Fixed t μ) (hp : M.Classes π μ) :
    Function.Injective (M.quotient π).kernel := by
  have he := M.classes_equitable π ht hm hp
  have hr := M.reconstruct π ht hm (fun a b => (hp a b).mp)
  intro c d h
  obtain ⟨a,rfl⟩ := π.property c
  obtain ⟨b,rfl⟩ := π.property d
  apply (hp _ _).mpr
  rw [M.same_iff,← hr]
  have hc : Continuous (fun u => (M.field a u - M.field b u)^2) :=
    ((M.field_cont a).sub (M.field_cont b)).pow 2
  rw [M.lift_integral π _ hc]
  have hf : (M.quotient π).field (π.val a) = (M.quotient π).field (π.val b) :=
    congrArg linearTest h
  simp [M.field_lift π he,hf]

theorem classes_positive (ht : 0 < t) (hm : M.Fixed t μ) (hp : M.Classes π μ)
    (c : C → ℝ) (hc : c ≠ 0) :
    0 < ∫ u, (linearTest (c ∘ π.val) u)^2 ∂μ.toMeasure := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_
  intro hz
  have he := (M.moment_zero_iff π ht hm hp _).mp hz.symm
  apply hc
  funext d
  have h : (M.coarsePrior π).weight d * c d = 0 := by
    rw [← he d,coarsePrior,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases e : π.val a = d <;> simp [part,e]
  exact (mul_eq_zero.mp h).resolve_left (M.coarse_pos π d).ne'

/-- A candidate family with numbered representatives of all finite partitions. -/
abbrev Candidates (L : Type*) := ∀ m : ℕ, Grouping L (Fin m) → Prop

def Coarsest (P : Candidates L) (r : Setoid L) : Prop :=
  (∃ m π, P m π ∧ ∀ a b, π.val a = π.val b ↔ r.r a b) ∧
    ∀ m π, P m π → ∀ a b, π.val a = π.val b → r.r a b

omit [Fintype L] in
theorem coarsest_unique {P : Candidates L} {r s : Setoid L}
    (hr : Coarsest P r) (hs : Coarsest P s) : r = s := by
  obtain ⟨⟨m,π,hp,hπ⟩,h1⟩ := hr
  obtain ⟨⟨n,τ,hq,hτ⟩,h2⟩ := hs
  apply Setoid.ext
  intro a b
  exact ⟨fun h => h2 m π hp _ _ ((hπ a b).mpr h),fun h => h1 n τ hq _ _ ((hτ a b).mpr h)⟩

theorem coarsest_of_test {P : Candidates L} (ht : 0 < t) (hm : M.Fixed t μ)
    (h : ∀ m (π : Grouping L (Fin m)), P m π ↔ M.Equitable π ∧ M.Collapses π μ) :
    Coarsest P (M.relation μ) := by
  obtain ⟨m,ρ,hρ⟩ := M.classes_exist μ
  exact ⟨⟨m,ρ,(h m ρ).mpr ⟨M.classes_equitable ρ ht hm hρ,fun a b => (hρ a b).mp⟩,hρ⟩,
    fun _ _ hp => ((h _ _).mp hp).2⟩

def byValue (t : ℝ) : Candidates L := fun _ ρ =>
  M.Equitable ρ ∧ (M.quotient ρ).F t = M.F t

def byBoth (t : ℝ) : Candidates L := fun _ ρ =>
  M.Equitable ρ ∧ (M.quotient ρ).F t = M.F t ∧ (M.quotient ρ).topH t = M.topH t

theorem left_of_least (ht : 0 < t) (hm : M.Maximizes t μ)
    (hl : ∀ ν, M.Maximizes t ν → Astra.Refines μ ν) :
    ∃! r : Setoid L, Coarsest (M.byValue t) r := by
  have h : Coarsest (M.byValue t) (M.relation μ) := by
    apply M.coarsest_of_test ht hm.1
    intro m ρ
    exact and_congr_right fun he => M.value_of_least ρ ht he hm hl
  exact ⟨_,h,fun _ hr => coarsest_unique hr h⟩

theorem current_of_unique (ht : 0 < t) (hm : M.Top t μ)
    (hu : ∀ ν, M.Top t ν → ν = μ) :
    ∃! r : Setoid L, Coarsest (M.byBoth t) r := by
  have h : Coarsest (M.byBoth t) (M.relation μ) := by
    apply M.coarsest_of_test ht hm.1.1
    intro m ρ
    exact and_congr_right fun he => M.value_top_of_unique ρ ht he hm hu
  exact ⟨_,h,fun _ hr => coarsest_unique hr h⟩

end SBM
end Visibility
