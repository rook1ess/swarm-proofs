module
public import Visibility.GramCoercivity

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


def totalWeight (y : Y) := ∑ a, (W.kernel a).weight y

def cutoff (L : Type*) [Fintype L] (C : ℝ) := 2*(Fintype.card L:ℝ)^2*C

theorem weight_total : ∑ y, totalWeight W y = Fintype.card L := by
  unfold totalWeight
  rw [Finset.sum_comm]
  simp [FiniteLaw.total]

theorem weight_le (a : L) (y : Y) : (W.kernel a).weight y ≤ totalWeight W y :=
  Finset.single_le_sum (f := fun i => (W.kernel i).weight y)
    (fun _ _ => (W.positive _ _).le) (Finset.mem_univ _)

theorem cutoff_nonneg (L : Type*) [Fintype L] (hc : 0 ≤ C) : 0 ≤ cutoff L C := by
  unfold cutoff;positivity

theorem common_bound [Nonempty L] (h : MomentBound W C) :
    2*Fintype.card L ≤ cutoff L C*∑ y, floorWeight W y := by
  have he := mul_le_mul_of_nonneg_left (common_mass W h)
    (show 0 ≤ 2*(Fintype.card L:ℝ) by positivity)
  rw [mul_one] at he
  unfold cutoff
  linarith only [he]

theorem common_average [Nonempty L] (h : MomentBound W C) (hc : 0 ≤ C)
    (F : Y → ℝ) (hF : ∀ y, 0 ≤ F y) {x : ℝ} (hx : 0 ≤ x)
    (hu : ∀ y, totalWeight W y ≤ cutoff L C*floorWeight W y → x ≤ F y) :
    x ≤ (2*Fintype.card L*C)*∑ y, floorWeight W y * F y := by
  have hk := cutoff_nonneg L hc
  have he (y) : cutoff L C*floorWeight W y*x ≤
      totalWeight W y*x + cutoff L C*(floorWeight W y*F y) := by
    have hp := floor_positive W y
    rcases le_total (totalWeight W y) (cutoff L C*floorWeight W y) with hl|hl
    · have hn : 0 ≤ totalWeight W y := Finset.sum_nonneg fun _ _ => (W.positive _ _).le
      apply le_add_of_nonneg_of_le (mul_nonneg hn hx)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu y hl) (mul_nonneg hk hp.le)
    · exact (mul_le_mul_of_nonneg_right hl hx).trans
        (le_add_of_nonneg_right (mul_nonneg hk (mul_nonneg hp.le (hF y))))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun y _ => he y
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul,
    weight_total,← Finset.mul_sum] at hh
  have hh' := (mul_le_mul_of_nonneg_right (common_bound W h) hx).trans hh
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card L:ℝ) by positivity)
  unfold cutoff at hh'
  linarith only [hh']

end Ordered
end Visibility
