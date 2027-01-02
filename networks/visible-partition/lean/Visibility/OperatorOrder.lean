module
public import Visibility.MarkSuperposition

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

def objective : Test X := Classical.choose (package (F := W.info) (bound_exists W))

theorem objective_law : unpack (objective W) = W.info :=
  Classical.choose_spec (package (F := W.info) (bound_exists W))

theorem admits (f : Test X) : Limited (unpack f) := ⟨‖f‖,norm_nonneg _,norm_bound f⟩

theorem act_mono {f g : Test X} (h : f ≤ g) : act W f ≤ act W g :=
  fun q => expect_mono _ fun y => h ⟨q.law.posterior W.kernel y⟩

theorem act_improves : objective W ≤ act V (objective W) := by
  intro q
  change unpack (objective W) q.law ≤ unpack (act V (objective W)) q.law
  rw [act_eval,objective_law]
  exact W.info_mono _ _

theorem act_flow_read (f : Test X) (t : ℝ) :
    unpack (flow W t f) P = observed P (Side.empty X) W 1 (unpack f) t := by
  rw [observed_condition,one_mul,empty_condition]

theorem flow_mono {t : ℝ} (ht : 0 ≤ t) {f g : Test X} (h : f ≤ g) :
    flow W t f ≤ flow W t g := by
  intro q
  change unpack (flow W t f) q.law ≤ unpack (flow W t g) q.law
  rw [act_flow_read,act_flow_read]
  have he := observed_compare q.law (Side.empty X) W zero_le_one ht (admits f) (admits g)
    (C := 1) (D := 1) (fun P => by rw [one_mul,one_mul];exact h ⟨P⟩)
  simpa only [one_mul] using he

theorem flow_improves {t : ℝ} (ht : 0 ≤ t) : objective W ≤ flow V t (objective W) := by
  intro q
  change unpack (objective W) q.law ≤ unpack (flow V t (objective W)) q.law
  rw [act_flow_read,objective_law]
  have hs := sum_values q.law (Side.empty X) V (F := W.info) (bound_exists W) 1 t
  have he := (pois_total (1*t)).mul_right (W.info q.law)
  rw [one_mul (W.info q.law)] at he
  apply hasSum_le _ he hs
  intro k
  apply mul_le_mul_of_nonneg_left _ (pois_nonneg (mul_nonneg zero_le_one ht) k)
  exact W.info_mono _ _

theorem flow_order {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    flow V s (objective W) ≤ flow V t (objective W) := by
  have he := flow_mono V hs (flow_improves W V (sub_nonneg.mpr hst))
  rwa [← mul_apply_eq_comp,← flow_add,add_sub_cancel] at he

end MarkFlow
end Visibility
