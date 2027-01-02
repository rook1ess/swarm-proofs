module
public import Visibility.StrongNoise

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

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}


variable {J : Type*} [Fintype J] (H : Side L J)

omit [DecidableEq L] in
theorem cutoff_pos (L : Type*) [Fintype L] [Nonempty L] (hc : 0 < C) : 0 < cutoff L C := by
  unfold cutoff
  positivity

omit [DecidableEq L] [Nonempty L] in
theorem weight_max (y : Y) (u : Msg L) : W.weight y u ≤ totalWeight W y := by
  apply le_trans _ (linear_const (totalWeight W y) u).le
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (weight_le W a y) (u.property.1 a)

omit [DecidableEq L] [Nonempty L] in
theorem weight_min (y : Y) (u : Msg L) : floorWeight W y ≤ W.weight y u := by
  apply le_trans (linear_const (floorWeight W y) u).symm.le
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (floor_le W a y) (u.property.1 a)

omit [DecidableEq L] in
theorem positive_posterior (hp : 0 < ρ) (hu : deep ρ u) (hc : 0 < C)
    (y : Y) (hy : totalWeight W y ≤ cutoff L C*floorWeight W y) :
    deep (ρ/cutoff L C) (W.posterior y u) := by
  intro a
  apply le_of_mul_le_mul_left _ (W.weight_pos y u)
  rw [W.bayes]
  calc
    _ ≤ cutoff L C*floorWeight W y*(ρ/cutoff L C) :=
      mul_le_mul_of_nonneg_right ((weight_max W y u).trans hy) (div_nonneg hp.le (cutoff_pos L hc).le)
    _ = floorWeight W y*ρ := by have := cutoff_pos L hc; field_simp
    _ ≤ _ := mul_le_mul (floor_le W a y) (hu a) hp.le (W.positive _ _).le

def reveals (H : Side L J) := ∀ f : C(Msg L,ℝ), Supported f →
  ∀ u, 4⁻¹*gain noisy u f ≤ gain H u f

theorem simultaneous_reveals {I : Type*} [Fintype I] (R : I → Side L Bool) :
    reveals (simultaneous R) :=
  fun _ hf u => all_gain (family R) u hf

theorem positive_gain (hp : 0 < ρ) (hu : deep ρ u) (hc : 0 < C)
    (hw : MomentBound W C) (hh : reveals H) (hf : Supported f)
    {x : ℝ} (hx : 0 ≤ x) (h : ∀ z, deep (ρ/cutoff L C) z → x ≤ gain noisy z f) :
    4⁻¹*x ≤ (2*Fintype.card L*C)*W.test (fun z => gain H z f) u := by
  have he := common_average W hw hc.le (fun y => gain H (W.posterior y u) f)
    (fun _ => gain_nonnegative _ _ hf) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4⁻¹) hx)
    (fun y hy => (mul_le_mul_of_nonneg_left (h _ (positive_posterior W hp hu hc y hy))
      (by norm_num)).trans (hh _ hf _))
  exact he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (weight_min W i u) (gain_nonnegative _ _ hf)) (by positivity))

end Ordered
end Visibility
