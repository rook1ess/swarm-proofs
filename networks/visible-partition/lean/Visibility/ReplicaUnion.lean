module
public import Visibility.ReplicaTail

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L I : Type*} [Fintype L] [Fintype I] (M : SBM L) {n : ℕ}
  {s : ℕ → ℝ} {t ε : ℝ}

theorem replica_union (E : I → Labels n L → Labels n L → Prop) :
    M.replicated n t (fun x y => ∃ i, E i x y) ≤ ∑ i, M.replicated n t (E i) := by
  classical
  have he (x y : Labels n L) : hit (fun z => ∃ i, E i x z) y ≤ ∑ i, hit (E i x) y := by
    by_cases h : ∃ i, E i x y
    · obtain ⟨j,hj⟩ := h
      apply le_trans _ (Finset.single_le_sum (f := fun i => hit (E i x) y)
        (fun i _ => (hit_mem _ _).1) (Finset.mem_univ j))
      exact (hit_mem _ _).2.trans_eq (by simp [hit,hj])
    simp only [hit,h,↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split <;> norm_num
  unfold replicated replicas twice
  simp only [← expect_fintype_sum]
  exact expect_mono _ fun _ => expect_mono _ fun x => expect_mono _ (he x)

theorem replica_tails (f h : I → L → ℝ) (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t))
    (hz : ∀ i, energy (f i) (M.rightLaw t).val = 0) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      n*M.replicated n (s n) (fun x y => ∃ i, ε < crossOverlap (f i) (h i) x y) ≤ C := by
  choose C hC hv using fun i => M.replica_tail (f i) (h i) ht hs (hz i) he
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,?_⟩
  filter_upwards [eventually_all.mpr hv] with n hn
  apply (mul_le_mul_of_nonneg_left (M.replica_union
    (fun i x y => ε < crossOverlap (f i) (h i) x y)) (Nat.cast_nonneg n)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hn i

end SBM
end Visibility
