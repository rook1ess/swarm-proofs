module
public import Visibility.ProbeRecursion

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


def productField (u v : Msg L) (i : L) := M.field i u * M.field i v

include hd hw in
theorem product_open (u v : Msg L) :
    OpenBox (d*d) (b*b) (productField M u v) := by
  intro i
  have hu := column_open M hw u i
  have hv := column_open M hw v i
  exact ⟨mul_lt_mul' hu.1.le hv.1 hd.le (M.field_pos _ _),
    mul_lt_mul' hu.2.le hv.2 (M.field_pos _ _).le (hd.trans (hu.1.trans hu.2))⟩

theorem product_mass (w u v : Msg L) :
    linearTest (productField M u v) w = M.link w v * M.link (attach M w v) u := by
  conv_rhs => rhs; rw [SBM.link]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,attach_join M w v i]
  unfold productField
  ring

theorem product_attach (hc : 0 < c) (hh : Box c e (productField M u v)) (w : Msg L) :
    tilted hc hh w = attach M (attach M w v) u := by
  apply Subtype.ext
  funext i
  apply mul_left_cancel₀ (hc.trans_le (range_mean hh w).1).ne'
  rw [ratio_weight hc hh,product_mass,mul_assoc,
    attach_join M (attach M w v) u i,← mul_assoc,attach_join M w v i]
  unfold productField
  ring

variable (hB : Bridge M t b K)
include hd hw hR ht ho he hx hy hB in
theorem product_zero (hz : probeGap M x.val y.val u = 0)
    (hv : v ∈ carrier M d b K x y) :
    readout x.val (productField M u v) = readout y.val (productField M u v) := by
  have hh := (product_open M hd hw u v).close
  apply (sub_eq_zero.mp _).symm
  rw [probe_recursion M hd hw hR ht ho he hx hy (mul_pos hd hd) hh]
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae (μ := (meanLaw M hR.cont x y).toMeasure)] with w hw'
  have hw'' := carrier_mean M hd ho hR.cont hw'
  have hmem := carrier_insert M hd hw hR ht he hB hx hy hw'' hv
  rw [product_attach M (mul_pos hd hd) hh,zero_attach M hd hw hR ht he hx hy hz hmem,mul_zero]
  rfl

end Leaf
end Visibility
