module
public import Visibility.FixedReveal
public import Visibility.GraphConsequences

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) (f : L → ℝ)
    {t ε : ℝ}

theorem sparse_exposed (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hz : energy f (M.rightLaw t).val = 0) (hε : 0 < ε) :
    ∀ᶠ z in sparseBudgets, ∀ S : Finset (Fin z.2), 4*S.card ≤ z.1 →
      ∀ W : Labels z.2 L → Score z.2, reads S W → M.exposedSq (s z.2) f W ≤ ε := by
  obtain ⟨B,hB,hf⟩ := bounded f
  have hδ : 0 < ε/4 := by positivity
  have h := M.sparse_posterior_support ht s hs (energy f) (energy_cont f) 0
    (fun x hx => (energy_mono f hx.2.2).trans_eq hz) _ hδ
  have hc := (step_zero (Fintype.card L)).const_mul (B^2)
  rw [mul_zero] at hc
  have hr : ∀ᶠ z in sparseBudgets, z.1 ≤ z.2 :=
    sparse_iff.mpr ⟨1,by intro m n _ hn; simpa using hn⟩
  filter_upwards [h,budget_large.eventually (hc.eventually_lt_const hδ),hr,
    budget_large.eventually (eventually_gt_atTop (0:ℕ))] with z ha hb hn hm
  have : NeZero z.2 := ⟨(hm.trans_le hn).ne'⟩
  intro S hS W hw
  rw [sample_energy] at ha
  exact (M.reveal_bound _ f hf hm hn S hS W hw).trans (by linarith)

/-- Any score is allowed to use the graph and an arbitrary fixed set of
true labels. The bound is uniform in this set and the entire scoring rule. -/
theorem sparse_invisible (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hz : energy f (M.rightLaw t).val = 0) (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n in atTop, ∀ S : Finset (Fin n), D*S.card ≤ n →
      ∀ W : Labels n L → Score n, reads S W →
      (M.joint n (s n)).expect (fun z => correlation f (W z.1) z) ≤ ε := by
  obtain ⟨K,hK⟩ := sparse_iff.mp (M.sparse_exposed f ht hs hz (show 0 < ε^2 by positivity))
  refine ⟨4*(K+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (K*(K+1))] with n hn
  intro S hS W hw
  let m := n / (K+1)
  have hm : K ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < K+1)).mpr hn
  have hm' : K*m ≤ n :=
    (Nat.mul_le_mul_right m (show K ≤ K+1 by omega)).trans (Nat.mul_div_le n (K+1))
  have h₄ : 4*S.card ≤ m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < K+1)).mpr
    rwa [Nat.mul_right_comm]
  apply le_of_sq_le_sq _ hε.le
  exact ((M.joint n (s n)).sq_expect_le_expect_sq _).trans (hK m n hm hm' S h₄ W hw)

end SBM
end Visibility
