module
public import Visibility.ChordRule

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


variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
  {A : I → M.Domain → M.Domain} {B : I → M.Domain → ℝ} {a : I → ℝ}

theorem integral_test_limit (hc : ∀ i, Continuous (A i))
    (ha : ∀ x, Tendsto (fun i => (A i x).val) l (𝓝 (K x).val))
    (x y : M.Domain) (f : C(Msg L,ℝ)) :
    Tendsto (fun i => integralTest M (A i) x y f) l (𝓝 (integralTest M K x y f)) := by
  unfold integralTest
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact Eventually.of_forall fun i =>
      ((Star.eval_cont f).comp (trace_cont M (hc i) x y)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs];exact eval_absolute _ _
  · exact integrable_const _
  · exact Eventually.of_forall fun s =>
      (Star.eval_cont f).continuousAt.tendsto.comp (ha (onLine M x y s))

variable [l.NeBot]

theorem Rule.limit (hc : Continuous K) (hr : ∀ i, Rule M (a i) (A i) (B i))
    (ht : Tendsto a l (𝓝 t))
    (ha : ∀ x, Tendsto (fun i => (A i x).val) l (𝓝 (K x).val))
    (hb : ∀ x y, Tendsto (fun i => B i y-B i x) l (𝓝 (V y-V x))) :
    Rule M t K V := by
  have hc' (i) := (hr i).cont
  refine ⟨hc,?_,?_⟩
  · intro x y
    have he := hb x y
    simp only [(hr _).site x y] at he
    exact tendsto_nhds_unique he (ht.mul ((integral_test_limit M hc' ha x y
      (probeGap M x.val y.val)).sub_const _))
  intro x y f
  have he : Tendsto (fun i => gap (A i y).val (A i x).val f) l
      (𝓝 (gap (K y).val (K x).val f)) :=
    ((Star.eval_cont f).continuousAt.tendsto.comp (ha y)).sub
      ((Star.eval_cont f).continuousAt.tendsto.comp (ha x))
  simp only [(hr _).child x y f] at he
  exact tendsto_nhds_unique he (ht.mul (integral_test_limit M hc' ha x y
    (childDiff M x.val y.val f)))

end Leaf
end Visibility
