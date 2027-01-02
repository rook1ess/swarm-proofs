module
public import Visibility.MixedFamily
public import Visibility.ActivationFamily

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
open Mother Quadrature Real
universe u

theorem strong : reference.{u}.Strong := fun i => (reference_range i).1

def family (x : Code) := reference.{u}.child (original strong (profile x))

theorem profile_cont (i : Kind) :
    Continuous (fun x => (profile x).r i) := activation_cont i.down

theorem family_cont : Continuous family.{u} := original_cont strong profile_cont

theorem family_mixed :
    MixedBound (fun x => observe (family.{u} x) 1) (observe reference.{u}.parent 1)
      (1/(4*exp (reference.{u}.shiftCharge 13))) := by
  obtain ⟨K,hk,h⟩ := separated.{u}
  exact family_bound strong (fun i => (reference_range i).2) profile hk h

theorem no_uniform : ¬ UniformDetection (fun x => observe (family.{u} x) 1)
    (observe reference.{u}.parent 1) (1/(4*exp (reference.{u}.shiftCharge 13))) :=
  mixed_obstruction family_mixed

variable {Y : Type*} [MetricSpace Y] {T : Parameter.{u} Y}

/-- Every estimable metric-valued parameter takes the value of the reference
model at some member of this fixed family. -/
theorem metric_collision (ht : Estimable T) :
    ∃ x, T _ (family x) 1 = T _ reference.parent 1 :=
  coincides family_cont (by positivity) no_uniform ht

theorem reduction_to_cycles (h : ∀ x, ∃ A : Test, Settles reference.{u}.parent A ∧
    Negative (observe reference.{u}.parent 1) A ∧ Positive (observe (family.{u} x) 1) A)
    (ht : Estimable T) : ¬ DeterminesIntegers T :=
  metric_reduction family_cont (reference.degree_injective reference_inj)
    (by positivity) family_mixed h ht

end NoFinest
end Visibility
