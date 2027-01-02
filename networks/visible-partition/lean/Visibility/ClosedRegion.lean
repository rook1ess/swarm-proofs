module
public import Visibility.SupportInsertion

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


def carrier (d b : ℝ) (K : M.Domain → M.Domain) (x y : M.Domain) :=
  closure (Region M d b K x y)

variable {w v : Msg L}

include hd hw hR ht he

theorem region_insert (hB : Bridge M t b K) (hx : K x = x) (hy : K y = y)
    (h₁ : w ∈ Region M d b K x y) (h₂ : v ∈ Region M d b K x y) :
    attach M w v ∈ Region M d b K x y := by
  obtain ⟨a,ha,ha'⟩ := h₁
  obtain ⟨u,hu,hu'⟩ := h₂
  have hku := invariant M hd hw hR ht he hx hy hu
  exact ⟨_,Slice.half M hd ha hku,hB.insert M ht ha' hu'⟩

theorem carrier_insert (hB : Bridge M t b K) (hx : K x = x) (hy : K y = y)
    (h₁ : w ∈ carrier M d b K x y) (h₂ : v ∈ carrier M d b K x y) :
    attach M w v ∈ carrier M d b K x y := by
  let A := Region M d b K x y
  have h : (w,v) ∈ closure (A ×ˢ A) := by rw [closure_prod_eq];exact ⟨h₁,h₂⟩
  exact closure_minimal (s := A ×ˢ A) (t := {p : Msg L × Msg L | attach M p.1 p.2 ∈ closure A})
    (fun p hp => subset_closure (region_insert M hd hw hR ht he hB hx hy hp.1 hp.2))
    (isClosed_closure.preimage (attach_cont M)) h

omit hd in
theorem carrier_zero (h₁ : w ∈ carrier M d b K x y) : probeGap M x.val y.val w = 0 := by
  have hw' : ∀ i j, M.kernel i j ∈ Set.Icc d b := fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩
  exact closure_minimal (fun _ hw'' => region_zero M hR ht hw' he hw'')
    (isClosed_eq (probeGap M x.val y.val).continuous continuous_const) h₁

theorem carrier_propagate (hx : K x = x) (hy : K y = y) (hc : 0 < c) (hh : Box c e h)
    (hz : readout x.val h = readout y.val h)
    (h₁ : w ∈ carrier M d b K x y) :
    probeGap M x.val y.val (tilted hc hh w) = 0 := by
  have hc' : Continuous (tilted hc hh) :=
    Continuous.subtype_mk (continuous_pi fun i => ratio_cont hc h i) _
  exact closure_minimal (fun _ hw' => propagate_zero M hd hw hR ht he hx hy hc hh hz hw')
    (isClosed_eq ((probeGap M x.val y.val).continuous.comp hc') continuous_const) h₁

end Leaf
end Visibility
