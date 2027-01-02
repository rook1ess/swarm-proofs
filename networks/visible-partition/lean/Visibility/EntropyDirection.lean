module
public import Visibility.FunctionSlope
public import Visibility.RawTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

def logarithm (hd : 0 < d) (g : L → ℝ) : C(Msg L,ℝ) :=
  ⟨fun u => log (max (d/2) (linearTest g u)),(continuous_const.max (linear_cont g)).log
    (fun _ => (lt_of_lt_of_le (half_pos hd) (le_max_left _ _)).ne')⟩

def gradient (hd : 0 < d) (g : L → ℝ) (i : L) := position i * logarithm hd g

def word (j i : L) : Fin 2 → L := headLabel j (headLabel i Fin.elim0)

theorem raw_pair (hd : 0 < d) (g : L → ℝ) (j i : L) :
    raw hd g (word j i) = position i * position j * reciprocal hd g := by
  rw [word,raw_more,raw,Fin.prod_univ_succ]
  simp [headLabel,mul_comm]

variable [DecidableEq L]

theorem along_local (hd : 0 < d) (j : L) (c s : ℝ) (hg : Box d b (along g j c s)) :
    ∀ᶠ t in 𝓝 s, ∀ u : Msg L, d/2 < linearTest (along g j c t) u := by
  have he : ∀ᶠ t in 𝓝 s, ∀ a, 3*d/4 ≤ along g j c t a := by
    apply eventually_all.mpr
    intro a
    have hc : Continuous (fun t => along g j c t a) := by unfold along;fun_prop
    exact hc.continuousAt.eventually_const_le (by linarith [(hg a).1])
  filter_upwards [he] with t ht
  intro u
  have h : 3*d/4 ≤ linearTest (along g j c t) u := by
    conv_lhs => rw [← mul_one (3*d/4),← u.property.2,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (u.property.1 _)
  linarith

theorem line_rate (g : L → ℝ) (j : L) (c s : ℝ) (u : Msg L) :
    HasDerivAt (fun t => linearTest (along g j c t) u) (c*u.val j) s := by
  have he (t : ℝ) : linearTest (along g j c t) u =
      linearTest g u + t*(c*u.val j) := by
    simp [linearTest,along,add_mul,Finset.sum_add_distrib,mul_assoc]
  simp_rw [he]
  simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (c*u.val j)).const_add (linearTest g u)

theorem log_derivative (hd : 0 < d) (j : L) (c s : ℝ) (hg : Box d b (along g j c s)) :
    HasDerivAt (fun t => logarithm hd (along g j c t))
      (c • (position j * reciprocal hd (along g j c s))) s := by
  have hc : Continuous fun t => reciprocal hd (along g j c t) :=
    continuous_reciprocal hd g (fun a => if a=j then c else 0)
  apply slope_continuous _ (fun t => c • (position j * reciprocal hd (along g j c t)))
    _ (((continuous_const (y := c)).smul ((continuous_const (y := position j)).mul hc)).continuousAt)
  have he := along_local hd j c s hg
  filter_upwards [eventually_eventually_nhds.mpr he] with t ht
  intro u
  have hx := ht.self_of_nhds u
  have hv := (line_rate g j c t u).log ((half_pos hd).trans hx).ne'
  refine HasDerivAt.congr_of_eventuallyEq (f := fun z => log (linearTest (along g j c z) u)) ?_ ?_
  · simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,
      reciprocal,ContinuousMap.coe_mk,max_eq_right hx.le,position]
    simpa only [div_eq_mul_inv,mul_assoc] using hv
  filter_upwards [ht] with z hz
  simp only [logarithm,ContinuousMap.coe_mk,max_eq_right (hz u).le]

end ReplicaMetric
end Visibility
