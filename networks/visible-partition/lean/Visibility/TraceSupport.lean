module
public import Visibility.ClockRule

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

variable {d b : ℝ} {D : Law L} {h : L → ℝ}


theorem interval_support {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    s ∈ interval.support := by
  have h : Set.Ioo (0:ℝ) 1 ⊆ interval.support := by
    intro x hx
    apply Measure.interior_inter_support
    exact ⟨mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds hx.1 hx.2),
      by rw [Measure.support_eq_univ]; trivial⟩
  have he := closure_minimal h Measure.isClosed_support
  rw [closure_Ioo zero_ne_one] at he
  exact he hs

theorem trace_zero (hc : Continuous K) (x y : M.Domain) {f : C(Msg L,ℝ)}
    (hn : ∀ u, 0 ≤ f u) (he : integralTest M K x y f = 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Star.eval f (trace M K x y s) = 0 := by
  let g := fun a => Star.eval f (trace M K x y a)
  have hg : Continuous g := (Star.eval_cont f).comp (trace_cont M hc x y)
  have hv : Integrable g interval := trace_family M hc x y f
  have hp : ∀ a, 0 ≤ g a := fun _ => integral_nonneg hn
  have hz : g =ᵐ[interval] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hp) hv).mp he
  change g s = 0
  by_contra hne
  have hu : {a | g a ≠ 0} ∈ 𝓝 s :=
    (isClosed_eq hg continuous_const).isOpen_compl.mem_nhds hne
  exact (Measure.mem_support_iff_forall s |>.mp (interval_support hs) _ hu).ne' (ae_iff.mp hz)

theorem trace_vanish (hc : Continuous K) (x y : M.Domain) {f : C(Msg L,ℝ)}
    (hn : ∀ u, 0 ≤ f u) (he : integralTest M K x y f = 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) {u : Msg L} (hu : u ∈ (trace M K x y s).toMeasure.support) :
    f u = 0 :=
  zero_on_support f.continuous hn (trace_zero M hc x y hn he hs) hu

theorem trace_endpoints (hc : Continuous K) (x y : M.Domain) {f : C(Msg L,ℝ)}
    (hn : ∀ u, 0 ≤ f u) (he : integralTest M K x y f = 0)
    {u : Msg L} (hu : u ∈ (K x).val.toMeasure.support ∨ u ∈ (K y).val.toMeasure.support) :
    f u = 0 := by
  rcases hu with hu|hu
  · apply trace_vanish M hc x y hn he (s := 0) ⟨le_rfl,zero_le_one⟩
    rwa [trace,line_start]
  apply trace_vanish M hc x y hn he (s := 1) ⟨zero_le_one,le_rfl⟩
  rwa [trace,line_finish]

end Leaf
end Visibility
