module
public import Visibility.DoubleInsertion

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

variable {c e : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hR : Rule M t K V) (ht : 0 < t) (ho : Below d b x.val y.val)
    (he : siteValue M t V x = siteValue M t V y)

variable (hx : K x = x) (hy : K y = y) {w u v : Msg L}


theorem readout_eval (hc : 0 < c) (hh : Box c e h) (μ : Law L) :
    Star.eval (entropyTest hc h) μ = readout μ h := readout_apply hc hh μ

theorem mean_bounds (hc : Continuous K) (f : C(Msg L,ℝ)) {a z : ℝ}
    (hb : ∀ s, a ≤ Star.eval f (trace M K x y s) ∧ Star.eval f (trace M K x y s) ≤ z) :
    a ≤ Star.eval f (meanLaw M hc x y) ∧ Star.eval f (meanLaw M hc x y) ≤ z := by
  rw [mean_law_eval,integralTest]
  have hl := integral_mono (integrable_const a) (trace_family M hc x y f) (fun s => (hb s).1)
  have hr := integral_mono (trace_family M hc x y f) (integrable_const z) (fun s => (hb s).2)
  simp only [integral_const,probReal_univ,one_smul] at hl hr
  exact ⟨hl,hr⟩

include hd hw hR ht ho he hx hy

theorem trace_between (hc : 0 < c) (hh : Box c e h) (s : ℝ) :
    readout x.val h ≤ readout (trace M K x y s) h ∧
      readout (trace M K x y s) h ≤ readout y.val h := by
  have hu : Slice M d b x y (onLine M x y s) := chord_order hd ho s
  have hp := slice_price M hR ht (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩) he hu
  have hl := upgrade M hd hw hR ht hu.1 hp hc hh
  have hr := upgrade M hd hw hR ht hu.2 (hp.symm.trans he) hc hh
  rw [hx] at hl
  rw [hy] at hr
  exact ⟨hl,hr⟩

theorem mean_between (hc : 0 < c) (hh : Box c e h) :
    readout x.val h ≤ readout (meanLaw M hR.cont x y) h ∧
      readout (meanLaw M hR.cont x y) h ≤ readout y.val h := by
  rw [← readout_eval hc hh (meanLaw M hR.cont x y)]
  apply mean_bounds M hR.cont
  intro s
  rw [readout_eval hc hh]
  exact trace_between M hd hw hR ht ho he hx hy hc hh s

theorem mean_order (hc : 0 < c) (e : ℝ) :
    Below c e x.val (meanLaw M hR.cont x y) ∧ Below c e (meanLaw M hR.cont x y) y.val :=
  ⟨fun _ hh => (mean_between M hd hw hR ht ho he hx hy hc hh).1,
    fun _ hh => (mean_between M hd hw hR ht ho he hx hy hc hh).2⟩

end Leaf
end Visibility
