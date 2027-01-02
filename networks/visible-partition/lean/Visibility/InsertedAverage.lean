module
public import Visibility.ChordMajorant

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)


def extra (ν : Law L) (f : C(Msg L,ℝ)) := partialMap (action ν) (childAction M f)

theorem extra_apply (ν : Law L) (f : C(Msg L,ℝ)) (w : Msg L) :
    extra M ν f w = ∫ u, M.link w u*f (attach M w u) ∂ν.toMeasure := rfl

theorem extra_nonneg (ν : Law L) {f : C(Msg L,ℝ)} (hf : ∀ u, 0 ≤ f u) (w : Msg L) :
    0 ≤ extra M ν f w :=
  integral_nonneg fun u => mul_nonneg (M.link_pos w u).le (hf (attach M w u))

theorem inserted_average (ν : Law L) (f : C(Msg L,ℝ)) (t : ℝ) (v : Children L k) :
    ∫ u, M.test t (W.kernelTest f) (insertChild 0 u v) ∂ν.toMeasure =
      M.test t (W.kernelTest (extra M ν f)) v := by
  rw [child_average,joint_test]
  rfl

theorem positive_test {f : C(Msg L,ℝ)} (hf : ∀ u, 0 ≤ f u) (t : ℝ) (v : Children L k) :
    0 ≤ M.test t (W.kernelTest f) v := by
  rw [joint_test]
  exact expect_nonneg _ fun y => mul_nonneg (W.factor_pos _ _ _ _).le (hf _)

def layer (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) (k : ℕ) :=
  ∫ v, M.test t (W.kernelTest f) v ∂draws μ k

theorem layer_nonneg {f : C(Msg L,ℝ)} (hf : ∀ u, 0 ≤ f u) (t : ℝ) (μ : Law L) (k : ℕ) :
    0 ≤ layer M W t f μ k :=
  integral_nonneg (fun v => positive_test M W hf t v)

theorem layer_sum (ht : 0 ≤ t) (hm : M.HasPrior μ) (f : C(Msg L,ℝ)) :
    HasSum (fun k => pois t k*layer M W t f μ k) (Star.eval f (W.update M ht hm)) :=
  (bp_moment M W ht hm f).sum

theorem layer_extra {f : C(Msg L,ℝ)} (hf : ∀ u, 0 ≤ f u)
    (t : ℝ) (μ ν : Law L) (k : ℕ) :
    layer M W t (extra M ν f) μ k ≤
      2^(k+1)*layer M W t f (chord μ ν (1/2)) (k+1) := by
  let ρ := chord μ ν (1/2)
  let F := M.test (k := k+1) t (W.kernelTest f)
  have hc : Continuous F := M.test_cont _ (W.kernelTest f).continuous
  have hn : ∀ v, 0 ≤ F v := positive_test M W hf t
  have he (v : Children L k) := (half_gain μ ν (hc.comp (slot_cont 0 v)) (fun u => hn _)).2
  have hh := integral_mono (μ := draws ρ k) (compact_int (first_cont hc ν))
    ((compact_int (first_cont hc ρ)).const_mul 2) he
  rw [integral_const_mul,← first_out ρ hc] at hh
  have hb := tensor_majorant μ ν (first_cont hc ν) (fun v => integral_nonneg (fun u => hn _))
  have h := hb.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  unfold F at h
  simp only [inserted_average,← mul_assoc,← pow_succ] at h
  exact h

end Leaf
end Visibility
