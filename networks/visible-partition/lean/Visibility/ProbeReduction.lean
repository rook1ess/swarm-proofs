module
public import Visibility.CoverMoments

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

universe v
variable [DecidableEq L] (M : SBM L)

theorem compression (hd : 0 < d) (hb : d < b) (hr : 1 < r)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (T : ℝ) :
    ∃ (S : Finset (L → ℝ)) (C : ℝ), (∀ g ∈ S, Box d b g) ∧ 0 ≤ C ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t, t ≤ T →
      ∀ {Z : Type v} [Fintype Z] (W : Side L Z) (μ ν : Law L),
      radius (gap μ ν) hd b r ≤
      C*signal hd S (gap μ ν) +
        4*(radius (errorMap M W ht μ) hd b r + radius (errorMap M W ht ν) hd b r) := by
  obtain ⟨N,m,he⟩ := finite_reduction M hd hb.le hr hw T
  obtain ⟨S,B,hS,hB,h⟩ := cover_band (L := L) hd hb hr.le N m (1/4) (by norm_num)
  refine ⟨S,4*B,hS,by positivity,?_⟩
  intro t ht ht' Z _ W μ ν
  have hh := (le_abs_self _).trans (h (gap μ ν))
  linarith only [he t ht ht' W μ ν,hh]

variable {t : ℝ} {Y : Type*} [Fintype Y] (W : Side L Y)

omit [DecidableEq L] in
theorem update_steady (ht : 0 ≤ t) (μ : Law L)
    (hs : ∀ f : C(Msg L,ℝ), Visibility.Star.eval f μ = M.bpValue t μ (W.kernelTest f)) :
    errorMap M W ht μ = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [error_eval,Side.discrepancy,Side.prediction,hs f,sub_self]
  rfl

omit [DecidableEq L] in
theorem radius_vanish (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    radius (0 : Dual L) hd b r = 0 := by
  apply le_antisymm _ (radius_nonneg _ hd hb hr)
  apply radius_le _ hd hb hr
  intro k g _
  simp [sheet]

end ReplicaMetric
end Visibility
