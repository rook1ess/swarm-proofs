module
public import Visibility.WeakRadius

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}


variable (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

theorem action_norm (μ : Law L) : ‖action μ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul,Real.norm_eq_abs]
  exact eval_absolute f μ

theorem gap_norm (μ ν : Law L) : ‖gap μ ν‖ ≤ 2 :=
  by
    unfold gap
    refine (norm_sub_le (action μ) (action ν)).trans ?_
    linarith only [action_norm μ,action_norm ν]

include hb hr in
theorem gap_cap (μ ν : Law L) : radius (gap μ ν) hd b r ≤ 2*b :=
  (radius_max _ hd hb hr).trans (mul_le_mul_of_nonneg_right (gap_norm _ _) (hd.le.trans hb))

include hb hr in
theorem radius_change (D E : Dual L) :
    |radius D hd b r-radius E hd b r| ≤ radius (D-E) hd b r := by
  have h := radius_add hd hb hr (D-E) E
  have g := radius_sub hd hb hr D (D-E)
  rw [sub_add_cancel] at h
  rw [sub_sub_cancel] at g
  exact abs_sub_le_iff.mpr ⟨by linarith only [h],by linarith only [g]⟩

include hb hr in
theorem square_change (μ ν ρ : Law L) :
    |radius (gap μ ν) hd b r ^ 2 - radius (gap μ ρ) hd b r ^ 2| ≤
      4*b*radius (gap ν ρ) hd b r := by
  have ha := radius_change hd hb hr (gap μ ρ) (gap μ ν)
  rw [show gap μ ρ-gap μ ν = gap ν ρ by unfold gap; abel] at ha
  rw [abs_sub_comm,sq_sub_sq,abs_mul,abs_of_nonneg
    (add_nonneg (radius_nonneg _ hd hb hr) (radius_nonneg _ hd hb hr))]
  exact mul_le_mul (by linarith only [gap_cap hd hb hr μ ρ,gap_cap hd hb hr μ ν])
    ha (abs_nonneg _) (by have := hd.trans_le hb; positivity)

variable {X : Type*} {l : Filter X} {A : X → Dual L}

include hb in
theorem radius_tendsto {D : Dual L} {C : ℝ} (hr : 1 < r)
    (hu : ∀ x, ‖A x‖ ≤ C) (h : ∀ f, Tendsto (fun x => A x f) l (𝓝 (D f))) :
    Tendsto (fun x => radius (A x) hd b r) l (𝓝 (radius D hd b r)) := by
  have he : Tendsto (fun x => radius (A x-D) hd b r) l (𝓝 0) := by
    apply weak_radius hd hb hr (C := C+‖D‖)
    · exact fun x => (norm_sub_le (A x) D).trans (add_le_add (hu x) le_rfl)
    · intro f
      simpa only [sub_self,sub_apply] using (h f).sub_const (D f)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x => by
    rw [Real.norm_eq_abs];exact radius_change hd hb hr.le _ _) he

include hb in
theorem radius_weak {ν : Law L} {m : X → Law L} (hr : 1 < r)
    (h : Tendsto m l (𝓝 ν)) :
    Tendsto (fun x => radius (gap (m x) ν) hd b r) l (𝓝 0) := by
  apply weak_radius hd hb hr (fun _ => gap_norm _ _)
  intro f
  have he := ((eval_cont f).continuousAt.tendsto.comp h).sub_const (Visibility.Star.eval f ν)
  rw [sub_self] at he
  exact he

end ReplicaMetric
end Visibility
