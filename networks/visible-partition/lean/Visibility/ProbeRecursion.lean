module
public import Visibility.Monochrome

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


theorem as_column (v w : Msg L) (hv : Box d b (columnMean M v)) :
    tilted hd hv w = attach M w v := by
  apply Subtype.ext
  funext i
  change ratio d (columnMean M v) i w = w.val i * M.field i v / M.link w v
  rw [ratio_eq hd hv,column_link,M.link_comm v w,mul_comm]
  rfl

include hd hw hR ht ho he hx hy in
theorem probe_recursion (hc : 0 < c) (hh : Box c e h) :
    readout y.val h - readout x.val h =
    t * (∫ w, linearTest h w * probeGap M x.val y.val (tilted hc hh w)
      ∂(meanLaw M hR.cont x y).toMeasure) := by
  have hp := hR.read M hc hh x y
  rw [hy,hx,← mean_law_eval M hR.cont] at hp
  rw [hp]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae (μ := (meanLaw M hR.cont x y).toMeasure)] with w hw'
  have hz := carrier_zero M hw hR ht he (carrier_mean M hd ho hR.cont hw')
  apply entropy_diff M hd hw hc hh x.property y.property ho
  rw [row_readout,row_readout]
  exact (sub_eq_zero.mp hz).symm

include hd hw hR ht ho he hx hy in
theorem harmonic (v : Msg L) :
    probeGap M x.val y.val v = t * (∫ w, M.link w v *
      probeGap M x.val y.val (attach M w v) ∂(meanLaw M hR.cont x y).toMeasure) := by
  have hh := (column_open M hw v).close
  have hp := probe_recursion M hd hw hR ht ho he hx hy hd hh
  simp only [row_readout,column_link,as_column M hd v _ hh,M.link_comm v] at hp
  exact hp

include hd hw hR ht he hx hy in
theorem zero_attach (hz : probeGap M x.val y.val v = 0)
    (hmem : w ∈ carrier M d b K x y) :
    probeGap M x.val y.val (attach M w v) = 0 := by
  have hh := (column_open M hw v).close
  rw [← as_column M hd v w hh]
  apply carrier_propagate M hd hw hR ht he hx hy hd hh _ hmem
  rw [row_readout,row_readout]
  exact (sub_eq_zero.mp hz).symm

end Leaf
end Visibility
