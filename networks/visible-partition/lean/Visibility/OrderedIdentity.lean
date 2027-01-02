module
public import Visibility.ProbeIdentity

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


variable (hB : Bridge M t b K) (hD : D = x.val ∨ D = y.val)
    (hi : ∃ w ∈ carrier M d b K x y, Interior w)

include hd hw hR ht ho he hx hy hB hD hi

theorem comparison :
    Walk.Comparison M t d b x.val y.val (meanLaw M hR.cont x y) D (carrier M d b K x y) where
  time := ht
  lower := hd
  box := hw
  left := x.property
  right := y.property
  order := ho
  lhs := carrier_left M ho hx
  rhs := carrier_right M ho hy
  pure := monochrome M hd hw hR ht ho he hB hx hy hi
  region := fun _ hu => carrier_zero M hw hR ht he hu
  exchange := path_exchange M hd hw hR ht ho he hx hy hB hD
  recursion := harmonic M hd hw hR ht ho he hx hy

/-- Uniqueness. The stability input is stated as discounted mean path loss
at either endpoint. No restriction on the rank of the positive kernel. -/
theorem ordered_unique (hs : Walk.Stable M t D) : x = y := by
  have ha := comparison M hd hw hR ht ho he hx hy hB hD hi
  obtain ⟨w,hw',hi'⟩ := hi
  have hz := Walk.probe_vanish M ha hw' hi' hs
  obtain ⟨i,_⟩ := SBM.some_pos w
  apply Subtype.ext
  apply readout_identifies M hd x.property y.property ((hw i i).1.trans (hw i i).2)
  intro g hg
  apply (sub_eq_zero.mp _).symm
  rw [probe_recursion M hd hw hR ht ho he hx hy hd hg]
  simp only [hz,mul_zero,integral_zero]

omit he hD in
theorem ordered_equal_value (hH : M.H x.val = M.H y.val) (hV : V x = V y)
    (hs : Walk.Stable M t x.val ∨ Walk.Stable M t y.val) : x = y := by
  have hp : siteValue M t V x = siteValue M t V y := by rw [siteValue,siteValue,hH,hV]
  rcases hs with h|h
  · exact ordered_unique M hd hw hR ht ho hp hx hy hB (Or.inl rfl) hi h
  exact ordered_unique M hd hw hR ht ho hp hx hy hB (Or.inr rfl) hi h

end Leaf
end Visibility
