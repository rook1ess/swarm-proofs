module
public import Visibility.EnergyLimit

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


def sizeFactor (L : Type*) [Fintype L] (d b : ℝ) :=
  Fintype.card L * (Fintype.card L * (b/d * (b/d)))

theorem sizeFactor_nonneg (L : Type*) [Fintype L] (d b : ℝ) :
    0 ≤ sizeFactor L d b := by
  unfold sizeFactor
  rw [← sq]
  positivity

include hd hw

theorem right_bound (p : Children L k) (u v a : Msg L) :
    value M p u v ≤ b/d * value M p u a :=
  (div_le_iff₀ (value_pos M p u a)).mp (odds_range M hd hw v a p u).2

theorem left_bound (p : Children L k) (u v a : Msg L) :
    value M p u v ≤ b/d * value M p a v := by
  simpa only [value_flip] using right_bound M hd hw (flip p) v u a

theorem total_bound (p : Children L k) (u v : Msg L) :
    total M p ≤ sizeFactor L d b * value M p u v := by
  obtain ⟨i,_⟩ := SBM.some_pos u
  have hb := hd.trans_le ((hw i i).1.trans (hw i i).2)
  calc
    _ ≤ ∑ _i : L, ∑ _j : L, b/d * (b/d * value M p u v) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact (right_bound M hd hw p (vertex i) (vertex j) v).trans
        (mul_le_mul_of_nonneg_left (left_bound M hd hw p (vertex i) v u) (div_pos hb hd).le)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sizeFactor,mul_assoc]

end Walk
end Visibility
