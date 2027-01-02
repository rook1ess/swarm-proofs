module
public import Visibility.FieldScore

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

open ReplicaMetric SBM Astra.Binary
variable {n : ℕ} [NeZero n] [DecidableEq L] (M : SBM L) (R : Side L Y) (H : Side L Z)
  {t b d r : ℝ}

variable [Nonempty L]

def noiseD (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :=
  observed (M.iid n) (experiment M R sm hu) (site (noisy (L := L)) n) n
    (dependence (uniform (Fin n)) (labelsAt n))

theorem noiseD_zero (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    noiseD M R sm hu 0 = R.meanDependence M t n := by
  rw [noiseD,observed_zero,Side.meanDependence,R.full_append M sm hu]
  rfl

theorem noiseD_range (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    {z : ℝ} (hz : 0 ≤ z) : noiseD M R sm hu z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨observed_nonneg _ _ _ (Nat.cast_nonneg _) hz (limited_dependence _ _)
    (fun Q => dependence_nonneg _ _ Q),
   observed_le _ _ _ (Nat.cast_nonneg _) hz (limited_dependence _ _)
    (fun Q => unit_dependence Q _ _)⟩

theorem curvature_graph (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    {z : ℝ} (hz : 0 ≤ z) :
    scale L^2 * (n*noiseD M R sm hu z) ≤ 40*bending M R noisy sm hu z ∧
    bending M R noisy sm hu z ≤ scale L^2 * (n*noiseD M R sm hu z) :=
  curvature_bounds (M.iid n) (experiment M R sm hu) uniform_full (labelsAt n)
    (Nat.cast_nonneg n) hz

theorem curvature_range (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    {z : ℝ} (hz : 0 ≤ z) :
    bending M R noisy sm hu z ∈ Set.Icc (0:ℝ) (scale L^2*n) := by
  obtain ⟨hl,hv⟩ := curvature_graph M R sm hu hz
  obtain ⟨hd,hD⟩ := noiseD_range M R sm hu hz
  constructor
  · have he := le_trans (by positivity) hl
    linarith only [he]
  · rw [← mul_assoc] at hv
    exact hv.trans (mul_le_of_le_one_right (by positivity) hD)

theorem curvature_at_origin (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    scale L^2 * (n*R.meanDependence M t n) ≤ 40*bending M R noisy sm hu 0 ∧
    bending M R noisy sm hu 0 ≤ scale L^2 * (n*R.meanDependence M t n) := by
  rw [← noiseD_zero M R sm hu]
  exact curvature_graph M R sm hu le_rfl

end MarkFlow
end Visibility
