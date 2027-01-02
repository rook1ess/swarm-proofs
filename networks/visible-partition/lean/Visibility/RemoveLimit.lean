module
public import Visibility.RootRemoval

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Grow Visibility.Star Real Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L) {T ε : ℝ}

theorem remove_limit (hT : 0 < T) (F : C(Msg L × Law L,ℝ)) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ t ∈ Set.Ioc 0 T,
      let s := oldDensity n t
      |M.graphEval t m (localTest F (0 : Fin (n+1))) -
        M.graphEval (n := n) s m (M.singleTest s F)| ≤ ε := by
  obtain ⟨_,b,_,hb,hw⟩ := M.two_sided_bound
  have hp := zero_lt_one.trans_le hb
  have h₄ : 0 < ε/4 := by positivity
  obtain ⟨C,hC,h⟩ := M.remove_root F h₄
  have h₀ := (((step_zero (Fintype.card L:ℝ)).sqrt).const_mul
    (exp (T*b)*Fintype.card L)).const_mul C
  simp only [sqrt_zero,mul_zero,rootStep] at h₀
  filter_upwards [eventually_gt_atTop (0:ℕ), h₀.eventually_lt_const h₄] with m hm h₁
  have hz (a : ℝ) : Tendsto (fun n : ℕ => a / (n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.const_div_atTop a).comp (tendsto_add_atTop_nat 1)
  filter_upwards [small_eventually hT hb,(hz C).eventually_lt_const h₄,
    (hz (m*(2*‖F‖))).eventually_lt_const h₄] with n hn h₂ h₃
  intro inst t ht s
  have hs := old_pos ht.1 hn.1
  have hst : oldDensity n t ≤ T := (old_lt ht.1 n).le.trans ht.2
  have sm := hn.2.reduce (div_pos hs hn.1) (div_le_div_of_nonneg_right hst hn.1.le)
  have hc : C*(exp (s*b)*Fintype.card L*√((Fintype.card L:ℝ)/√m)) ≤ ε/4 := by
    apply le_trans _ h₁.le
    unfold s
    gcongr
  apply (h n sm (fun a i => (hw a i).2) m hm).trans
  rw [mul_add C,← mul_div_assoc,mul_one]
  unfold s at *
  linarith

end SBM
end Visibility
