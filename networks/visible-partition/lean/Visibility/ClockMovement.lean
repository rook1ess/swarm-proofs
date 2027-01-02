module
public import Visibility.OrderedMovement

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)


universe v w

theorem absorb_shift {x y v K A u a e : ℝ} (hk : 0 < K) (ha : 0 ≤ A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (h : x ≤ K*(v+(a+y))) (hy : a+y ≤ e+A*u) :
    x ≤ K*(1+A)*(v+u+e) := by
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  linarith only [hy,hu,mul_nonneg ha hv,mul_nonneg ha he]

include hb hr hw

theorem clock_movement [DecidableEq L] (T U : ℝ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Y : Type v} [Fintype Y] (W : Side L Y),
    ∀ {Z : Type w} [Fintype Z] (H : Side L Z),
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
    ∀ {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν), Astra.Refines μ ν →
    ∀ s z : ℝ, 0 ≤ s → s ≤ z → z ≤ U →
      radius (gap ν μ) hd b r ≤ K*(t*variation M μ ν + (z-s) +
        (radius (gap ν (clockBP M W H ht hn z)) hd b r +
          radius (gap μ (clockBP M W H ht hm s)) hd b r)) := by
  obtain ⟨K,hK,hh⟩ := finite_movement.{max v w} M hd hb hr hw T
  have hbp := hd.trans hb
  have hc : 0 ≤ 3*exp U*b := by positivity
  refine ⟨K*(1+3*exp U*b),by positivity,?_⟩
  intro Y _ W Z _ H t ht ht' μ ν hm hn ho s z hs hz hu
  have h₁ := pulse_defect M W H ht hn 1 hs hd hb.le hr
  have h₂ := pulse_defect M W H ht hm 1 hs hd hb.le hr
  have h := ge_of_tendsto (((h₁.add h₂).const_add (t*variation M μ ν)).const_mul K)
    (Eventually.of_forall fun p => hh (augmented W H 1 s p) t ht ht' hm hn ho)
  apply absorb_shift hK hc (sub_nonneg.mpr hz) (mul_nonneg ht (variation_nonneg M ho))
    (add_nonneg (radius_nonneg _ hd hb.le hr.le) (radius_nonneg _ hd hb.le hr.le)) h
  have ht₁ := triangular hd hb hr ν (clockBP M W H ht hn z) (clockBP M W H ht hn s)
  have ht₂ : radius (gap (clockBP M W H ht hn z) (clockBP M W H ht hn s)) hd b r ≤
      3*exp U*b*(z-s) :=
    pulse_movement W H hd hb hr _ hs hz hu
  linarith only [ht₁,ht₂]

end Ordered
end Visibility
