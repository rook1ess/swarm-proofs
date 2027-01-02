module
public import Visibility.SignalTrace
public import Visibility.MetricCoincidence

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Mother NoFinest
variable {A : Type*} [Fintype A] {P : Mother A}

theorem detects_hidden (h : P.Strong) (R : Hidden A) :
    Positive (observe (P.child (original h R)) 1) (directional P (probeWeight P R)) := by
  classical
  have he := child_extension P (original h R)
  have hw := probe_unit P R h
  apply positive hw (he.variance hw (leading_one P R h))
  intro K
  rw [baseline,mass,predicted,← Finset.sum_add_distrib]
  apply le_of_eq
  exact Finset.sum_congr rfl fun j _ => by rw [he.trace_split,child_residual,mul_add,mul_one]

end Weighted

namespace NoFinest
open Weighted
universe u

theorem directional_tests (x : Code) :
    ∃ E : Test, Settles reference.{u}.parent E ∧
      Negative (observe reference.{u}.parent 1) E ∧ Positive (observe (family.{u} x) 1) E := by
  have hw := probe_unit reference.{u} (profile x) strong
  have he := leading_one reference.{u} (profile x) strong
  exact ⟨directional reference (probeWeight reference (profile x)),
    direction_settles hw he,parent_negative hw he,detects_hidden strong (profile x)⟩

theorem estimable_direction (x : Code) :
    ∃ F : Parameter.{u} ℤ, Estimable F ∧
      F _ (family x) 1 ≠ F _ reference.parent 1 := by
  obtain ⟨E,he,hq,hm⟩ := directional_tests.{u} x
  exact separates_bit (reference.parent.distinct_matches
    (reference.degree_injective reference_inj)) he hq hm

end NoFinest

universe u v
/-- No consistent metric-space-valued parameter determines every consistent
integer-valued parameter, even with arbitrary determining functions. -/
theorem no_finest {Y : Type v} [MetricSpace Y] {T : Parameter.{u} Y} (hT : Estimable T) :
    ¬ DeterminesIntegers T :=
  NoFinest.reduction_to_cycles NoFinest.directional_tests hT

theorem no_universal_parameter (Y : Type v) [MetricSpace Y] :
    ¬ ∃ T : Parameter.{u} Y, Estimable T ∧ DeterminesIntegers T := by
  rintro ⟨T,hT,h⟩
  exact no_finest hT h

end Visibility
