module
public import Visibility.MixedSquare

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


theorem loss_nonneg (p : Children L k) (r v a : Msg L) : 0 ≤ loss M p r v a := by
  rw [← jensen_row]
  exact jensen_nonneg (row_pos M p v) (row_pos M p a) r

include hd hw

theorem ratio_energy (p : Children L k) (r v a : Msg L) (i : L) :
    row M p a i * intensityKL (row M p v i / row M p a i)
      (quotient (row M p v) (row M p a) r) ≤ (sizeFactor L d b)^3 * sumEnergy M p := by
  rw [quotient_row,odds]
  apply (scaled_KL (row_pos M p v i) (row_pos M p a i)
    (value_pos M p r v) (value_pos M p r a)).trans
  apply (div_le_iff₀ (mul_pos (mul_pos (row_pos M p a i) (value_pos M _ _ _))
    (value_pos M _ _ _))).mpr
  apply (cross_square M p r v a i).trans
  rw [mul_comm ((sizeFactor L d b)^3),mul_assoc]
  exact mul_le_mul_of_nonneg_left (triple_bound M hd hw p r v a i) (sumEnergy_nonneg M p)

theorem loss_upper (p : Children L k) (r v a : Msg L) :
    loss M p r v a ≤ (sizeFactor L d b)^3 * sumEnergy M p := by
  rw [← jensen_row,← centered (row_pos M p v) (row_pos M p a)]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (ratio_energy M hd hw p r v a i) (r.property.1 i))).trans_eq
  rw [← Finset.sum_mul,r.property.2,one_mul]

theorem penalty_upper (p : Children L k) (r a : Msg L) (μ : Law L) :
    penalty M μ r a p ≤ (sizeFactor L d b)^3 * sumEnergy M p := by
  have hc : Continuous (fun v => loss M p r v a) :=
    loss_cont M continuous_const continuous_const continuous_id continuous_const
  apply (integral_mono (compact_int hc) (integrable_const _) (loss_upper M hd hw p r · a)).trans_eq
  rw [integral_const,probReal_univ,one_smul]

end Walk
end Visibility
