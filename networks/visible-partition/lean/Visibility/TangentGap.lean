module
public import Visibility.DirectionCoercivity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}


/-- An affine expansion, without any assumption on the sign of the remainder. -/
structure Expansion (f : C(Msg L,ℝ)) (R : Msg L → Msg L → ℝ) : Prop where
  zero : ∀ z, R z z = 0
  affine : ∀ z, ∃ c, ∀ u, f u = linearTest c u + R z u

theorem Expansion.support (h : Expansion f R) (hn : ∀ z u, 0 ≤ R z u) :
    Supported f := by
  refine ⟨f.continuous,fun z => ?_⟩
  obtain ⟨c,hc⟩ := h.affine z
  refine ⟨c,by rw [hc,h.zero,add_zero],fun u => ?_⟩
  rw [hc]
  exact le_add_of_nonneg_right (hn z u)

theorem Expansion.plus (h : Expansion f R) (k : Expansion g S) :
    Expansion (f+g) (fun z u => R z u + S z u) := by
  refine ⟨fun z => by simp [h.zero,k.zero],fun z => ?_⟩
  obtain ⟨c,hc⟩ := h.affine z
  obtain ⟨d,hd⟩ := k.affine z
  refine ⟨fun a => 1*c a+1*d a,fun u => ?_⟩
  rw [ContinuousMap.add_apply,hc,hd,linear_two]
  ring

theorem Expansion.diff (h : Expansion f R) (k : Expansion g S) :
    Expansion (f-g) (fun z u => R z u - S z u) := by
  refine ⟨fun z => by simp [h.zero,k.zero],fun z => ?_⟩
  obtain ⟨c,hc⟩ := h.affine z
  obtain ⟨d,hd⟩ := k.affine z
  refine ⟨fun a => c a-d a,fun u => ?_⟩
  rw [ContinuousMap.sub_apply,hc,hd,linear_diff]
  ring

theorem Expansion.scale (h : Expansion f R) (a : ℝ) :
    Expansion (a • f) (fun z u => a*R z u) := by
  refine ⟨fun z => by simp [h.zero],fun z => ?_⟩
  obtain ⟨c,hc⟩ := h.affine z
  refine ⟨fun i => a*c i + 0,fun u => ?_⟩
  rw [ContinuousMap.smul_apply,smul_eq_mul,hc,linear_combo]
  ring

theorem Expansion.sum {I : Type*} (J : Finset I) {F : I → C(Msg L,ℝ)}
    {E : I → Msg L → Msg L → ℝ} (h : ∀ i ∈ J, Expansion (F i) (E i)) :
    Expansion (∑ i ∈ J, F i) (fun z u => ∑ i ∈ J, E i z u) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => by simp,fun _ => ⟨fun _ => 0,fun _ => ?_⟩⟩
    simp [linear_const]
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).plus (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def Positive (D : Dual L) := ∀ F : C(Msg L,ℝ), Supported F → 0 ≤ D F

theorem gap_positive (h : Astra.Refines μ ν) : Positive (gap ν μ) :=
  fun f hf => sub_nonneg.mpr (h f hf)

theorem Expansion.compare {D : Dual L} (h : Expansion f R) (k : Expansion g S)
    (hp : Positive D) (he : ∀ z u, R z u ≤ S z u) : D f ≤ D g := by
  have hh := hp _ ((k.diff h).support (fun z u => sub_nonneg.mpr (he z u)))
  rw [map_sub] at hh
  exact sub_nonneg.mp hh

end Ordered
end Visibility
