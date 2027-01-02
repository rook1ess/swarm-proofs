module
public import Visibility.ProbeOrder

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


def Slice (d b : ℝ) (x y u : M.Domain) :=
  Below d b x.val u.val ∧ Below d b u.val y.val

def Region (d b : ℝ) (K : M.Domain → M.Domain) (x y : M.Domain) :=
  {w : Msg L | ∃ u : M.Domain, Slice M d b x y u ∧ w ∈ (K u).val.toMeasure.support}

theorem Slice.chord {u v : M.Domain} (hd : 0 < d) (hu : Slice M d b x y u)
    (hv : Slice M d b x y v) (ho : Below d b u.val v.val) (s : ℝ) :
    Slice M d b x y (onLine M u v s) := by
  have h := chord_order hd ho s
  exact ⟨hu.1.trans h.1,h.2.trans hv.2⟩

variable {u v : M.Domain} {w : Msg L} (hR : Rule M t K V)
    (ht : 0 < t) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)
    (he : siteValue M t V x = siteValue M t V y)

include hR ht hw he

theorem slice_price (hu : Slice M d b x y u) :
    siteValue M t V x = siteValue M t V u := by
  apply le_antisymm (hR.price_mono M ht.le hw hu.1)
  exact (hR.price_mono M ht.le hw hu.2).trans_eq he.symm

theorem region_zero (h : w ∈ Region M d b K x y) : probeGap M x.val y.val w = 0 := by
  obtain ⟨u,hu,hw'⟩ := h
  have e₁ := slice_price M hR ht hw he hu
  have e₂ := e₁.symm.trans he
  have h₁ := trace_endpoints M hR.cont x u (probe_order M hw hu.1)
    (hR.price_zero M ht e₁) (Or.inr hw')
  have h₂ := trace_endpoints M hR.cont u y (probe_order M hw hu.2)
    (hR.price_zero M ht e₂) (Or.inl hw')
  change M.probe u.val w - M.probe x.val w = 0 at h₁
  change M.probe y.val w - M.probe u.val w = 0 at h₂
  exact sub_eq_zero.mpr ((sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₁))

theorem slice_zero (hu : Slice M d b x y u) (hv : Slice M d b x y v)
    (ho : Below d b u.val v.val) (h : w ∈ Region M d b K x y) :
    readout u.val (columnMean M w) = readout v.val (columnMean M w) := by
  have e := region_zero M hR ht hw he h
  change M.probe y.val w - M.probe x.val w = 0 at e
  have hh := column_box M hw w
  apply le_antisymm (ho _ hh)
  exact (hv.2 _ hh).trans ((le_of_eq (by rw [row_readout,row_readout,sub_eq_zero.mp e] :
    readout y.val (columnMean M w) = readout x.val (columnMean M w))).trans (hu.1 _ hh))

end Leaf
end Visibility
