module
public import Visibility.MomentSeparation

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
universe v
variable {t : ℝ} {Y : Type*} [Fintype Y] (M : SBM L) (W : Side L Y)

theorem no_error (ht : 0 ≤ t) {x : M.Domain} (h : W.Steady M ht x) :
    errorMap M W ht x.val = 0 := by
  apply update_steady
  intro f
  have he : W.fuse (M.updateLaw ht x.property) = x.val :=
    congrArg Subtype.val h
  have hh := W.fuse_eval (M.updateLaw ht x.property) f.continuous
  rw [he] at hh
  rw [M.bpValue_eq ht x.property]
  exact hh

def readout (μ : Law L) (g : L → ℝ) :=
  ∫ u, Λ (linearTest g u) ∂μ.toMeasure

theorem readout_apply (hd : 0 < d) (hg : Box d b g) (μ : Law L) :
    action μ (entropyTest hd g) = readout μ g := by
  change (∫ u, entropyTest hd g u ∂μ.toMeasure) = _
  simp only [entropyTest_eval hd hg,readout]

theorem signal_zero (hd : 0 < d) {S : Finset (L → ℝ)} (hg : ∀ g ∈ S, Box d b g)
    {μ ν : Law L} (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (he : ∀ g ∈ S, readout μ g = readout ν g) : signal hd S (gap μ ν) = 0 := by
  have hc (a : L) : gap μ ν (position a) = 0 := sub_eq_zero.mpr ((hm a).trans (hn a).symm)
  have hp (g) (h : g ∈ S) : |gap μ ν (entropyTest hd g)| = 0 := by
    rw [gap,sub_apply,readout_apply hd (hg g h),readout_apply hd (hg g h),he g h,sub_self,abs_zero]
  simp only [signal,hc,abs_zero,Finset.sum_const_zero,zero_add]
  exact Finset.sum_eq_zero hp

variable [DecidableEq L]

theorem steady_probes (hd : 0 < d) (hb : d < b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (T : ℝ) :
    ∃ S : Finset (L → ℝ), (∀ g ∈ S, Box d b g) ∧
      ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
      ∀ {Z : Type v} [Fintype Z] (R : Side L Z) (x y : M.Domain),
      R.Steady M ht x → R.Steady M ht y →
      (∀ g ∈ S, readout x.val g = readout y.val g) → x = y := by
  obtain ⟨S,C,hS,_,hc⟩ := compression M hd hb (show 1 < (2:ℝ) by norm_num) hw T
  refine ⟨S,hS,?_⟩
  intro t ht hst Z _ R x y hx hy he
  have hr : 1 ≤ (2:ℝ) := by norm_num
  have hh := hc t ht hst R x.val y.val
  rw [signal_zero M hd hS x.property y.property he,
    no_error M R ht hx,no_error M R ht hy,radius_vanish hd hb.le hr] at hh
  apply Subtype.ext
  apply separates hd hb.le hr
  exact le_antisymm (by simpa only [mul_zero,zero_add] using hh) (radius_nonneg _ hd hb.le hr)

end ReplicaMetric
end Visibility
