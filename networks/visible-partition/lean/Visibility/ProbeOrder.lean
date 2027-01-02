module
public import Visibility.TraceSupport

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


def Below (d b : ℝ) (μ ν : Law L) := ∀ h, Box d b h → readout μ h ≤ readout ν h

theorem Below.refl (μ : Law L) : Below d b μ μ := fun _ _ => le_rfl

theorem Below.trans (a : Below d b μ ν) (c : Below d b ν D) :
    Below d b μ D := fun h hh => (a h hh).trans (c h hh)

theorem chord_readout (μ ν : Law L) (s : ℝ) (hd : 0 < d) (hh : Box d b h) :
    readout (chord μ ν s) h = (1-clip s)*readout μ h + clip s*readout ν h := by
  simp only [← readout_apply hd hh]
  exact chord_eval μ ν s (entropyTest hd h).continuous

theorem chord_order (hd : 0 < d) (h : Below d b μ ν) (s : ℝ) :
    Below d b μ (chord μ ν s) ∧ Below d b (chord μ ν s) ν := by
  have hs : 0 ≤ clip s := le_max_left _ _
  have ht : clip s ≤ 1 := max_le zero_le_one (min_le_right _ _)
  constructor
  · intro a ha
    rw [chord_readout μ ν s hd ha]
    linarith only [mul_le_mul_of_nonneg_left (h a ha) hs]
  intro a ha
  rw [chord_readout μ ν s hd ha]
  linarith only [mul_le_mul_of_nonneg_left (h a ha) (sub_nonneg.mpr ht)]

theorem row_readout (μ : Law L) (w : Msg L) :
    readout μ (columnMean M w) = M.probe μ w := by
  simp only [readout,column_link,SBM.probe]

theorem probe_order (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ho : Below d b μ ν)
    (w : Msg L) : 0 ≤ probeGap M μ ν w := by
  have he := ho _ (column_box M hw w)
  rw [row_readout,row_readout] at he
  exact sub_nonneg.mpr he

def siteValue (t : ℝ) (V : M.Domain → ℝ) (x : M.Domain) := V x + t*M.H x.val

theorem Rule.price (hr : Rule M t K V) (x y : M.Domain) :
    siteValue M t V y-siteValue M t V x =
      t*integralTest M K x y (probeGap M x.val y.val) := by
  unfold siteValue
  linarith only [hr.site x y]

theorem Rule.price_mono (hr : Rule M t K V) (ht : 0 ≤ t)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (ho : Below d b x.val y.val) :
    siteValue M t V x ≤ siteValue M t V y := by
  apply sub_nonneg.mp
  rw [hr.price M]
  exact mul_nonneg ht (integral_nonneg fun _ => integral_nonneg (fun u => probe_order M hw ho u))

theorem Rule.price_zero (hr : Rule M t K V) (ht : 0 < t)
    (he : siteValue M t V x = siteValue M t V y) :
    integralTest M K x y (probeGap M x.val y.val) = 0 :=
  (mul_eq_zero.mp ((hr.price M x y).symm.trans (sub_eq_zero.mpr he.symm))).resolve_left ht.ne'

end Leaf
end Visibility
