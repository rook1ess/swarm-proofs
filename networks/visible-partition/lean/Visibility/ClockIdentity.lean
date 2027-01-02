module
public import Visibility.OrderedIdentity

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


open MarkFlow
variable {Z : Type*} [Fintype Z] (H : Side L Z) [Nonempty L]

theorem clock_interior (ht : 0 ≤ t) (hz : 0 ≤ z) (x : M.Domain) :
    ∃ w ∈ (clock M W H ht z x).val.toMeasure.support, Interior w := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : L × L => cross W p.1 p.2 p.2) Finset.univ_nonempty
  let C := max 1 (cross W p.1 p.2 p.2)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hW : MomentBound W C := fun i j => (hp (i,j) (Finset.mem_univ _)).trans (le_max_right _ _)
  obtain ⟨a,ha,he'⟩ := uniform_interior M t z hC
  exact interior_point _ (ha.trans_le (he' W hW H t ht le_rfl z ⟨hz,le_rfl⟩ x))

include hd hw ht ho in
theorem clock_unique (hz : 0 ≤ z) (hx : clock M W H ht.le z x = x)
    (hy : clock M W H ht.le z y = y) (hH : M.H x.val = M.H y.val)
    (hV : pulsePotential M W H t hz x.val = pulsePotential M W H t hz y.val)
    (hs : Walk.Stable M t x.val ∨ Walk.Stable M t y.val) : x = y := by
  obtain ⟨w,hw',hi⟩ := clock_interior M W H ht.le hz x
  rw [hx] at hw'
  exact ordered_equal_value M hd hw (clock_rule M W H ht.le hz) ht ho hx hy
    (clock_bridge M W H ht.le hz (fun i j => (hw i j).2.le))
    ⟨w,carrier_left M ho hx hw',hi⟩ hH hV hs

end Leaf
end Visibility
