module
public import Visibility.DoubleDraw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


def bridgeMoment (μ : Law L) (a : L × L) := ∫ z, (middle z a)^2 ∂μ.toMeasure

def moment (μ : Law L) (k : ℕ) (i a : L × L) :=
  ∫ p, energy M p i a ∂draws μ k

theorem moment_nonneg (μ : Law L) (k : ℕ) (i a : L × L) : 0 ≤ moment M μ k i a :=
  integral_nonneg fun p => energy_nonneg M p i a

theorem part_mean (μ : Law L) (k : ℕ) (i : L × L) (a : CrossIndex L) :
    (∫ x, part M i a x ∂pairDraw μ k) =
      (∫ p, covariance M p i a.1 a.2 ∂draws μ k)^2 *
      (∫ z, middle z a.1 * middle z a.2 ∂μ.toMeasure) := by
  rw [pair_eval μ (part_cont M i a)]
  simp only [part,contribution,integral_const_mul,integral_mul_const]
  ring

theorem part_nonneg (μ : Law L) (k : ℕ) (i : L × L) (a : CrossIndex L) :
    0 ≤ ∫ x, part M i a x ∂pairDraw μ k := by
  rw [part_mean]
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun z =>
    mul_nonneg (middle_nonneg z _) (middle_nonneg z _))

theorem diagonal (μ : Law L) (k : ℕ) (i a : L × L) :
    (∫ x, part M i (a,a) x ∂pairDraw μ k) = (moment M μ k i a)^2 * bridgeMoment μ a := by
  rw [part_mean]
  simp only [covariance_self,← sq,moment,bridgeMoment]

end Walk
end Visibility
