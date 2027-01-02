module
public import Visibility.RuleLimit
public import Visibility.PulsePotential

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

variable {K : M.Domain → M.Domain} {V : M.Domain → ℝ} {x y : M.Domain}


open MarkFlow
variable {Z : Type*} [Fintype Z] (H : Side L Z)

theorem pulse_continuous (hz : 0 ≤ z) : Continuous (fun μ => pulse W H μ z) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  let F : C(Msg L,ℝ) := ⟨f,f.continuous⟩
  change Continuous (fun μ => Star.eval F (pulse W H μ z))
  simp_rw [fun μ => (pulse_series W H μ F hz).tsum_eq.symm]
  have hs := (pois_total z).summable.mul_right ‖F‖
  refine continuous_tsum ?_ hs ?_
  · intro k
    exact continuous_const.mul ((Star.eval_cont F).comp (program W H k).fuse_cont)
  intro k μ
  rw [norm_mul,Real.norm_of_nonneg (pois_nonneg hz k),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (eval_absolute F _) (pois_nonneg hz k)

def clock (ht : 0 ≤ t) (z : ℝ) (x : M.Domain) : M.Domain :=
  ⟨clockBP M W H ht x.property z,clock_bp_prior M W H ht x.property z⟩

theorem clock_continuous (ht : 0 ≤ t) (hz : 0 ≤ z) : Continuous (clock M W H ht z) :=
  Continuous.subtype_mk ((pulse_continuous W H hz).comp
    (continuous_subtype_val.comp (M.bp_continuous ht))) _

theorem clock_rule (ht : 0 ≤ t) (hz : 0 ≤ z) :
    Rule M t (clock M W H ht z) (fun x => pulsePotential M W H t hz x.val) := by
  have hp (x : M.Domain) :
      Tendsto (fun p => (augmented W H 1 z p).potential M t x.val) (𝓝[>] 0)
        (𝓝 (pulsePotential M W H t hz x.val)) :=
    pulse_potential_tends M W H 1 ht hz (u := fun _ => x.val) tendsto_const_nhds
  exact Rule.limit M (clock_continuous M W H ht hz)
    (fun p => finite_rule M (augmented W H 1 z p) ht) tendsto_const_nhds
    (fun x => clock_bp_limit M W H ht x.property 1 hz)
    (fun x y => (hp y).sub (hp x))

end Leaf
end Visibility
