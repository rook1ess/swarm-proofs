module
public import Visibility.PairMoment

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


theorem doubling (μ : Law L) (k : ℕ) (i a : L × L) :
    (moment M μ k i a)^2 * bridgeMoment μ a ≤ 4 * moment M μ (k+(k+1)) i i := by
  have hc := part_cont M (k := k) i
  have ht : Continuous (fun p : PairSpace L k => ∑ c, part M i c p) :=
    continuous_finsetSum _ fun c _ => hc c
  have he : Continuous (fun p : PairSpace L k => 4 * energy M (paired p) i i) :=
    continuous_const.mul ((energy_cont M i i).comp paired_cont)
  rw [← diagonal,moment,← paired_eval (k := k) μ (energy_cont M i i),← integral_const_mul]
  calc
    _ ≤ ∑ c, ∫ p, part M i c p ∂pairDraw μ k :=
      Finset.single_le_sum (f := fun c => ∫ p, part M i c p ∂pairDraw μ k)
        (fun c _ => part_nonneg M μ k i c) (Finset.mem_univ (a,a))
    _ = ∫ p, ∑ c, part M i c p ∂pairDraw μ k :=
      (integral_finsetSum _ (fun c _ => compact_int (hc c))).symm
    _ ≤ _ := integral_mono (compact_int ht) (compact_int he)
      (fun p => energy_join M p.1 p.2.2 p.2.1 i)

def score (t : ℝ) (μ : Law L) (k : ℕ) (i a : L × L) := t^k * moment M μ k i a

theorem score_nonneg (ht : 0 ≤ t) (μ : Law L) (k : ℕ) (i a : L × L) :
    0 ≤ score M t μ k i a := mul_nonneg (pow_nonneg ht k) (moment_nonneg M μ k i a)

theorem score_doubling (ht : 0 ≤ t) (μ : Law L) (k : ℕ) (i a : L × L) :
    (t * bridgeMoment μ a) * (score M t μ k i a)^2 ≤
      4 * score M t μ (k+(k+1)) i i := by
  have hh := mul_le_mul_of_nonneg_left (doubling M μ k i a) (pow_nonneg ht (k+(k+1)))
  unfold score
  rw [pow_add,pow_succ t k] at hh ⊢
  linarith only [hh]

end Walk
end Visibility
