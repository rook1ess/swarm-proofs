module
public import Visibility.OrderedSmoothing

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)

open Visibility.Star
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {m : X → Law L}


variable {A : Type*} [TopologicalSpace A]

def observable (x : X → A) : Subalgebra ℝ C(A,ℝ) where
  carrier := {f | Measurable (fun i => f (x i))}
  mul_mem' := by
    intro f g hf hg
    exact Measurable.mul hf hg
  one_mem' := measurable_const
  zero_mem' := measurable_const
  add_mem' := by
    intro f g hf hg
    exact Measurable.add hf hg
  algebraMap_mem' := by
    intro c
    change Measurable (fun i => (algebraMap ℝ C(A,ℝ) c) (x i))
    simp only [Algebra.algebraMap_eq_smul_one,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact measurable_const

theorem observable_all [CompactSpace A] {x : X → A} (hs : (observable x).SeparatesPoints)
    (F : A → ℝ) (hf : Continuous F) : Measurable (fun i => F (x i)) := by
  have he := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (observable x) hs
  let G : C(A,ℝ) := ⟨F,hf⟩
  have hm : G ∈ closure (↑(observable x) : Set C(A,ℝ)) := by
    change G ∈ (observable x).topologicalClosure
    rw [he]; trivial
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hm
  apply measurable_of_tendsto_metrizable (f := fun n i => g n (x i))
    (fun n => hg n)
  exact tendsto_pi_nhds.mpr fun i =>
    (ContinuousMap.evalCLM ℝ (M := ℝ) (x i)).continuous.continuousAt.tendsto.comp ht

theorem observable_integrable [CompactSpace A] {x : X → A} (hs : (observable x).SeparatesPoints)
    (F : A → ℝ) (hf : Continuous F) : Integrable (fun i => F (x i)) P := by
  let G : C(A,ℝ) := ⟨F,hf⟩
  exact Integrable.of_bound (observable_all hs F hf).aestronglyMeasurable ‖G‖
    (Eventually.of_forall fun i => G.norm_coe_le_norm _)

end Ordered
end Visibility
