module
public import Visibility.DecisionOrder

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Grow
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {t ε : ℝ}

theorem pinned_convergence (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => M.pinnedCost t m n / n) atTop (𝓝 (M.F t)) := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  have hl := M.entropy_limit ht
  have hu := hl.add (tendsto_natCast_atTop_atTop.const_div_atTop ((m:ℝ)*Fintype.card L))
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [small_eventually ht hb] with n hn
    have : NeZero n := ⟨(Nat.cast_pos.mp hn.1).ne'⟩
    have h := M.pinCost_bound hd hn.2 hw hm
    rw [pinnedCost_eq]
  · rw [le_div_iff₀ hn.1,mul_comm]
    exact sub_nonneg.mp h.1
  · rw [div_le_iff₀ hn.1,add_mul,div_mul_cancel₀ _ hn.1.ne']
    linarith [h.2]

theorem sum_penalty (ht : 0 < t) {g : Law L → ℝ} (hg : Continuous g)
    (hz : ∀ μ, M.Maximizes t μ → g μ ≤ 0) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      M.sampleEval (oldDensity n t) m n g + C * (M.pinnedCost t m (n+1) -
        M.pinnedCost t m n - M.F t) ≤ ε := by
  have h₄ : 0 < ε/4 := by positivity
  obtain ⟨C,hC,h⟩ := compact_penalty (M.fixed_compact ht.le).isClosed hg
    (continuous_const.sub (M.potential_cont ht.le))
    (fun μ hm => sub_nonneg.mpr (M.fixed_le ht.le hm))
    (fun μ hm he => hz μ ⟨hm,(sub_eq_zero.mp he).symm⟩) h₄
  let δ := ε/4/C
  have hd : 0 < δ := div_pos h₄ hC
  let G := fun μ => g μ - C*(M.F t - M.potential t μ)
  have hf := M.fixed_concentration ht (old_tendsto t) (f := G)
    (hg.sub (continuous_const.mul (continuous_const.sub (M.potential_cont ht.le))))
    (B := ε/4) (fun μ hm => sub_le_iff_le_add.mpr (h μ hm)) h₄
  have hu := uniform_density (F := M.potential) ht M.all_value_cont (old_tendsto t) hd
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hf,M.cavity_step ht hd] with m hm he hs
  filter_upwards [eventually_gt_atTop (0:ℕ),he,hs,hu] with n hn hx hy hh
  have inst : NeZero n := ⟨hn.ne'⟩
  have he' := @hy inst
  have hm' := M.sample_mono_law (f := fun μ => M.potential (oldDensity n t) μ - M.potential t μ)
    (g := fun _ => δ) (fun μ => (abs_le.mp (hh μ)).2) (oldDensity n t) m n
  rw [sample_sub,sample_const _ _ hm hn] at hm'
  unfold G at hx
  rw [sample_sub,sample_scale,sample_sub,sample_const _ _ hm hn] at hx
  rw [pinnedCost_eq,pinnedCost_eq]
  have heq : δ*C = ε/4 := div_mul_cancel₀ _ hC.ne'
  dsimp only at he'
  have hc := mul_le_mul_of_nonneg_left (add_le_add he' hm') hC.le
  linarith

end SBM
end Visibility
