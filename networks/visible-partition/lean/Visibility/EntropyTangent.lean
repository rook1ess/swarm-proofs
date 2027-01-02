module
public import Visibility.EntropyDirection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L]

theorem entropy_derivative (hd : 0 < d) (j : L) (c s : ℝ) (hg : Box d b (along g j c s)) :
    HasDerivAt (fun t => entropyTest hd (along g j c t))
      (c • gradient hd (along g j c s) j) s := by
  have hc := (log_derivative hd j c s hg).continuousAt
  refine slope_continuous _ (fun t => c • gradient hd (along g j c t) j) _
    ((continuousAt_const (y := c)).smul ((continuousAt_const (y := position j)).mul hc)) ?_
  have he := along_local hd j c s hg
  filter_upwards [eventually_eventually_nhds.mpr he] with t ht
  intro u
  have hx := ht.self_of_nhds u
  have hv := (Astra.deriv_Λ ((half_pos hd).trans hx)).comp t (line_rate g j c t u)
  refine HasDerivAt.congr_of_eventuallyEq (f := fun z => Λ (linearTest (along g j c z) u)) ?_ ?_
  · simp only [ContinuousMap.smul_apply,gradient,ContinuousMap.mul_apply,smul_eq_mul,
      logarithm,ContinuousMap.coe_mk,max_eq_right hx.le,position]
    convert hv using 1 <;> try rfl
    ring
  filter_upwards [ht] with z hz
  simp only [entropyTest,ContinuousMap.coe_mk,max_eq_right (hz u).le]

theorem probe_slope (D : Dual L) (hd : 0 < d) (j : L) (c s : ℝ) (hg : Box d b (along g j c s)) :
    HasDerivAt (fun t => D (entropyTest hd (along g j c t)))
      (c*D (gradient hd (along g j c s) j)) s := by
  have he := D.hasFDerivAt.comp_hasDerivAt s (entropy_derivative hd j c s hg)
  rw [map_smul,smul_eq_mul] at he
  exact he

theorem gradient_slope (D : Dual L) (hd : 0 < d) (j i : L) (c s : ℝ)
    (hg : Box d b (along g j c s)) :
    HasDerivAt (fun t => D (gradient hd (along g j c t) i))
      (c*D (raw hd (along g j c s) (word j i))) s := by
  have hv := (hasDerivAt_const s (position i)).mul (log_derivative hd j c s hg)
  rw [zero_mul,zero_add,mul_smul_comm,← mul_assoc,← raw_pair] at hv
  have he := D.hasFDerivAt.comp_hasDerivAt s hv
  rw [map_smul,smul_eq_mul] at he
  exact he

end ReplicaMetric
end Visibility
