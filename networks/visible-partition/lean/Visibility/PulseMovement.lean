module
public import Visibility.ChildMovement
public import Visibility.PulseSeries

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


include hb hr

theorem triangular (μ ν ρ : Law L) :
    radius (gap μ ρ) hd b r ≤ radius (gap μ ν) hd b r + radius (gap ν ρ) hd b r := by
  have he : gap μ ρ = gap μ ν + gap ν ρ := by unfold gap;abel
  rw [he]
  exact radius_add hd hb.le hr.le _ _

theorem perturbation (μ ν μ' ν' : Law L) :
    radius (gap ν μ-gap ν' μ') hd b r ≤
      radius (gap ν ν') hd b r + radius (gap μ μ') hd b r := by
  have he : gap ν μ-gap ν' μ' = gap ν ν'-gap μ μ' := by unfold gap;abel
  rw [he]
  exact radius_sub hd hb.le hr.le _ _

theorem radius_shift (μ ν μ' ν' : Law L) :
    radius (gap ν μ) hd b r ≤ radius (gap ν' μ') hd b r +
      (radius (gap ν ν') hd b r + radius (gap μ μ') hd b r) :=
  sub_le_iff_le_add'.mp ((le_abs_self _).trans ((radius_change hd hb.le hr.le _ _).trans
    (perturbation hd hb hr μ ν μ' ν')))

theorem pulse_movement (μ : Law L) (hs : 0 ≤ s) (hz : s ≤ z) (hu : z ≤ U) :
    radius (gap (pulse W H μ z) (pulse W H μ s)) hd b r ≤ 3*exp U*b*(z-s) := by
  have hc := sub_nonneg.mpr hz
  apply (radius_max _ hd hb.le hr.le).trans
  rw [show 3*exp U*b*(z-s) = (3*exp U*(z-s))*b by ring]
  apply mul_le_mul_of_nonneg_right _ (hd.le.trans hb.le)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [Real.norm_eq_abs]
  change |Star.eval f (pulse W H μ z)-Star.eval f (pulse W H μ s)| ≤ _
  rw [pulse_average W H μ f (hs.trans hz),pulse_average W H μ f hs]
  exact ((pulse_growth W H μ f).lip_forward hs hu hz).trans_eq (by ring)

include hw in
theorem error_step (ht : 0 ≤ t) (hm : M.HasPrior μ) :
    radius (errorMap M W ht (W.update M ht hm)) hd b r ≤
      exp (t*2*b)*radius (errorMap M W ht μ) hd b r := by
  rw [error_gap M W ht (W.update_prior M ht hm),error_gap M W ht hm,
    ← response_gap M W ht (W.update_prior M ht hm) hm]
  exact update_lip M W hd hb.le hr.le hw ht _ _

end Ordered
end Visibility
