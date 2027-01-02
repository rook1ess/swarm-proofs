module
public import Visibility.ChordSandwich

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


def LogMatch (μ ν : Law L) (h : L → ℝ) : Prop :=
  ∀ a : L → ℝ, (∫ w, linearTest a w * log (linearTest h w) ∂μ.toMeasure) =
    ∫ w, linearTest a w * log (linearTest h w) ∂ν.toMeasure

theorem LogMatch.symm (hl : LogMatch μ ν h) : LogMatch ν μ h :=
  fun a => (hl a).symm

theorem LogMatch.trans (hl : LogMatch μ ν h) (hr : LogMatch ν D h) : LogMatch μ D h :=
  fun a => (hl a).trans (hr a)

theorem match_of_readout (hc : 0 < c) (hh : OpenBox c e h)
    (hs : Below c e μ ν) (hz : readout μ h = readout ν h) : LogMatch μ ν h := by
  intro a
  let f := ∑ i, a i • gradient hc h i
  have hf (w : Msg L) : f w = linearTest a w * log (linearTest h w) := by
    have hl := (half_le_self hc.le).trans (range_mean hh.close w).1
    simp only [f,ContinuousMap.sum_apply,ContinuousMap.smul_apply,gradient,position,
      ContinuousMap.mul_apply,logarithm,ContinuousMap.coe_mk,max_eq_right hl,smul_eq_mul,
      ← mul_assoc,← Finset.sum_mul]
    rfl
  have he : gap ν μ f = 0 := by
    simp only [f,map_sum,map_smul,gradient_zero hc hs hh hz,smul_zero,Finset.sum_const_zero]
  rw [gap_eval] at he
  simp_rw [hf] at he
  exact (sub_eq_zero.mp he).symm

theorem LogMatch.scale (hm : M.HasPrior μ) (hn : M.HasPrior ν) (hl : LogMatch μ ν h)
    (hp : ∀ w, 0 < linearTest h w) {r : ℝ} (hr : 0 < r) :
    LogMatch μ ν (r • h) := by
  intro a
  have he (w : Msg L) : linearTest a w * log (linearTest (r • h) w) =
      log r * linearTest a w + linearTest a w * log (linearTest h w) := by
    have hh : linearTest (r • h) w = r * linearTest h w := by
      simp only [linearTest,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    rw [hh,log_mul hr.ne' (hp w).ne']
    ring
  have hc : Continuous (fun w => linearTest a w * log (linearTest h w)) :=
    (linear_cont a).mul ((linear_cont h).log fun w => (hp w).ne')
  have ha : Continuous (fun w => log r * linearTest a w) := continuous_const.mul (linear_cont a)
  simp_rw [he]
  rw [integral_add (compact_int ha) (compact_int hc),integral_add (compact_int ha) (compact_int hc),
    integral_const_mul,integral_const_mul,M.linear_mean hm,M.linear_mean hn,hl a]

end Leaf
end Visibility
