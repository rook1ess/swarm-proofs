module
public import Visibility.LocalTrace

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


include hd hw hR ht ho he

theorem upgrade (hc : 0 < c) (hh : Box c e h) :
    readout (K x).val h ≤ readout (K y).val h := by
  apply sub_nonneg.mp
  rw [hR.read M hc hh]
  exact mul_nonneg ht.le (trace_nonneg M (ordered_children M hd hw hc hh hR ht ho he))

theorem upgrade_zero (hc : 0 < c) (hh : Box c e h)
    (hz : readout (K x).val h = readout (K y).val h)
    {w : Msg L} (hmem : w ∈ (K x).val.toMeasure.support ∨ w ∈ (K y).val.toMeasure.support) :
    probeGap M x.val y.val (tilted hc hh w) = 0 := by
  have e₁ := (hR.read M hc hh x y).symm.trans (sub_eq_zero.mpr hz.symm)
  have e₂ := (mul_eq_zero.mp e₁).resolve_left ht.ne'
  have e₃ := local_endpoints M hR.cont x y (ordered_children M hd hw hc hh hR ht ho he) e₂ hmem
  have e₄ := trace_endpoints M hR.cont x y
    (probe_order M (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩) ho)
    (hR.price_zero M ht he) hmem
  change M.probe y.val w-M.probe x.val w = 0 at e₄
  have hv : readout x.val (columnMean M w) = readout y.val (columnMean M w) := by
    rw [row_readout,row_readout,sub_eq_zero.mp e₄]
  rw [entropy_diff M hd hw hc hh x.property y.property ho hv] at e₃
  exact (mul_eq_zero.mp e₃).resolve_left (hc.trans_le (range_mean hh w).1).ne'

theorem maps_order : Below d b (K x).val (K y).val :=
  fun _ hh => upgrade M hd hw hR ht ho he hd hh

omit ho in
theorem invariant (hx : K x = x) (hy : K y = y) {u : M.Domain}
    (hu : Slice M d b x y u) : Slice M d b x y (K u) := by
  have hp := slice_price M hR ht (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩) he hu
  have ha := maps_order M hd hw hR ht hu.1 hp
  have hb := maps_order M hd hw hR ht hu.2 (hp.symm.trans he)
  rw [hx] at ha
  rw [hy] at hb
  exact ⟨ha,hb⟩

omit ho in
theorem propagate_zero (hx : K x = x) (hy : K y = y) (hc : 0 < c) (hh : Box c e h)
    (hz : readout x.val h = readout y.val h)
    {w : Msg L} (hmem : w ∈ Region M d b K x y) :
    probeGap M x.val y.val (tilted hc hh w) = 0 := by
  obtain ⟨u,hu,hw'⟩ := hmem
  have hp := slice_price M hR ht (fun i j => ⟨(hw i j).1.le,(hw i j).2.le⟩) he hu
  have hl := upgrade M hd hw hR ht hu.1 hp hc hh
  have hr := upgrade M hd hw hR ht hu.2 (hp.symm.trans he) hc hh
  have he' : readout (K x).val h = readout (K y).val h := by rw [hx,hy,hz]
  have h₁ := le_antisymm hl (hr.trans_eq he'.symm)
  have h₂ := h₁.symm.trans he'
  have e₁ := upgrade_zero M hd hw hR ht hu.1 hp hc hh h₁ (Or.inr hw')
  have e₂ := upgrade_zero M hd hw hR ht hu.2 (hp.symm.trans he) hc hh h₂ (Or.inl hw')
  exact sub_eq_zero.mpr ((sub_eq_zero.mp e₂).trans (sub_eq_zero.mp e₁))

end Leaf
end Visibility
