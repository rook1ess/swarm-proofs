module
public import Visibility.OperatorOrder

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open BoundedContinuousFunction

attribute [local instance] operatorTopology operatorRational operatorTower operatorComm
variable {O : Type*} [Fintype O] (A : Side X O) {c : ℝ}

variable {T : Type*} [Fintype T] (U : Side X T) {a z s t : ℝ}

structure Part (c : ℝ) : Prop where
  split : SplitAt W V A c
  info : ∀ Q : FiniteLaw X, A.info Q = c*W.info Q+(1-c)*V.info Q
  pos : 0 < c
  small : c ≤ 1

def traceValue (f : Test X) (a z : ℝ) := unpack (act U (flow A (a*z) f)) P
def branch (f : Test X) (a z t : ℝ) :=
  unpack (act U (flow V (a*z) (flow W (a*t) f))) P

theorem trace_eq (f : Test X) (a z : ℝ) :
    traceValue P A U f a z = observed P U A a (unpack f) z :=
  (observed_condition P U A f a z).symm

theorem branch_eq (f : Test X) (a z t : ℝ) :
    branch P W V U f a z t =
      observed P U V a (unpack (flow W (a*t) f)) z :=
  (observed_condition P U V (flow W (a*t) f) a z).symm

theorem branch_trace (h : Part W V A c) (f : Test X) (a z : ℝ) :
    branch P W V U f a (z*(1-c)) (z*c) = traceValue P A U f a z := by
  rw [branch,traceValue,flow_split W V A h.split,← mul_assoc a z c,← mul_assoc a z (1-c),
    (flow_commute W V _ _).eq,mul_apply_eq_comp]

theorem trace_info (a z : ℝ) :
    traceValue P A U (objective W) a z = observed P U A a W.info z := by
  rw [trace_eq,objective_law]

theorem trace_order (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : s ≤ t) :
    traceValue P A U (objective W) a s ≤ traceValue P A U (objective W) a t :=
  act_mono U (flow_order W A (mul_nonneg ha hs) (mul_le_mul_of_nonneg_left ht ha)) ⟨P⟩

theorem branch_first (ha : 0 ≤ a) (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : s ≤ t) :
    branch P W V U (objective W) a s z ≤ branch P W V U (objective W) a t z := by
  unfold branch
  rw [← mul_apply_eq_comp (flow V _),(flow_commute V W _ _).eq,← mul_apply_eq_comp (flow V _),
    (flow_commute V W _ _).eq,mul_apply_eq_comp,mul_apply_eq_comp]
  exact act_mono U (flow_mono W (mul_nonneg ha hz)
    (flow_order W V (mul_nonneg ha hs) (mul_le_mul_of_nonneg_left ht ha))) ⟨P⟩

theorem branch_second (ha : 0 ≤ a) (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : s ≤ t) :
    branch P W V U (objective W) a z s ≤ branch P W V U (objective W) a z t :=
  act_mono U (flow_mono V (mul_nonneg ha hz)
    (flow_order W W (mul_nonneg ha hs) (mul_le_mul_of_nonneg_left ht ha))) ⟨P⟩

theorem trace_split (h : Part W V A c) (a z : ℝ) :
    traceValue P A U (objective A) a z =
      c*traceValue P A U (objective W) a z + (1-c)*traceValue P A U (objective V) a z := by
  have he : objective A = c • objective W + (1-c) • objective V := by
    ext q
    change unpack (objective A) q.law =
      c*unpack (objective W) q.law + (1-c)*unpack (objective V) q.law
    rw [objective_law,objective_law,objective_law,h.info]
  rw [he,traceValue,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  rfl

end MarkFlow
end Visibility
