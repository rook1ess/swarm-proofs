module
public import Visibility.EnergyControlsLoss

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}

variable (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)


theorem integrated_score (μ : Law L) (t : ℝ) (k : ℕ) :
    t^k * (∫ p, sumEnergy M p ∂draws μ k) = ∑ i, ∑ a, score M t μ k i a := by
  have hi (i : L × L) : Continuous (fun p : Children L k => ∑ a, energy M p i a) :=
    continuous_finsetSum _ fun a _ => energy_cont M i a
  unfold sumEnergy
  rw [integral_finsetSum _ (fun i _ => compact_int (hi i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun a _ => compact_int (energy_cont M i a)),Finset.mul_sum]
  rfl

theorem risk_nonneg (μ ν : Law L) (r a : Msg L) (k : ℕ) : 0 ≤ risk M μ ν r a k :=
  integral_nonneg fun p => integral_nonneg fun v => loss_nonneg M p r v a

include hd hw

theorem risk_bound (μ ν : Law L) (r a : Msg L) (k : ℕ) (ht : 0 ≤ t) :
    t^k * risk M μ ν r a k ≤ (sizeFactor L d b)^3 * (∑ i, ∑ l, score M t μ k i l) := by
  rw [← integrated_score,mul_left_comm ((sizeFactor L d b)^3),← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht k)
  apply integral_mono (compact_int (penalty_cont M ν r a))
    (compact_int (continuous_const.mul (sumEnergy_cont M)))
  exact fun p => penalty_upper M hd hw p r a ν

theorem Bounded.stable (h : Bounded M t μ) (ht : 0 ≤ t) : Stable M t μ := by
  obtain ⟨C,hC⟩ := h
  intro ν r _ c hc hc'
  let D : ℝ := (sizeFactor L d b)^3 * ∑ _i : L × L, ∑ _a : L × L, C
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').mul_const D
  rw [zero_mul] at htend
  apply squeeze_zero _ _ htend
  · intro k
    exact mul_nonneg (pow_nonneg (mul_nonneg hc.le ht) k) (risk_nonneg M μ ν r r k)
  intro k
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le k)
  apply (risk_bound M hd hw μ ν r r k ht).trans
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun a _ => hC k i a) (pow_nonneg (sizeFactor_nonneg _ _ _) _)

end Walk
end Visibility
