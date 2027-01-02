module
public import Visibility.SlopeError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open GraphKL Astra.Binary

namespace SBM
variable {L : Type*} [Fintype L] [DecidableEq L] (M : SBM L)
  {b d t ε : ℝ}

/-- Root-n accuracy, if available, controls the two pinned energies at
different graph densities in a bounded root-n window. The number of public
labels is fixed before passing to large n. -/
theorem window_slope (ht : 0 < t) (hr : M.RootError t) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      M.pinH (t-rootStep k n) m n ≤ M.H (M.leftLaw t).val + ε ∧
      M.H (M.rightLaw t).val ≤ M.pinH (t+rootStep k n) m n + ε := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨C,δ,hC,hδ,hR⟩ := hr
  let k := (4*C+2)/ε
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,?_⟩
  filter_upwards [slope_small (L := L) (by linarith : 0 < t+1) hd hb (half_pos hε),
    eventually_gt_atTop (0:ℕ)] with m hsmall hm
  filter_upwards [hsmall,hR,pin_cost_small (L := L) m,eventually_gt_atTop (0:ℕ),
    (step_zero k).eventually_lt_const ht,(step_zero k).eventually_lt_const hδ,
    (step_zero k).eventually_lt_const zero_lt_one] with n hs hr hp hn h₀ h₁ h₂
  have : NeZero n := ⟨hn.ne'⟩
  have hnp := Nat.cast_pos (α := ℝ) |>.mpr hn
  let z := rootStep k n
  have hz : 0 < z := div_pos hk (Real.sqrt_pos.2 hnp)
  have hz1 : z < 1 := h₂
  have hzδ : z < δ := h₁
  have hl : 0 < t-z := sub_pos.mpr h₀
  have hu : t+z ≤ t+1 := by linarith
  have hr' : 0 < t+z := by linarith
  have hc : z * (ε/2) = 2*(C/Real.sqrt n) + 1/Real.sqrt n := by
    unfold z rootStep k
    field_simp
    ring
  obtain ⟨hl₀,hl₁⟩ := abs_le.mp (hr (t-z) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hz]; exact hzδ.le))
  obtain ⟨hr₀,hr₁⟩ := abs_le.mp (hr (t+z) (by rw [add_sub_cancel_left,abs_of_pos hz]; exact hzδ.le))
  obtain ⟨hm₀,hm₁⟩ := abs_le.mp (hr t (by simpa using hδ.le))
  have hst := hs t ht (le_add_of_nonneg_right zero_le_one)
  have hsu := hs (t+z) hr' hu
  have he := (M.graph_slope hd hw hm hl (sub_lt_self _ hz) hst.1).1
  have he' := (M.graph_slope hd hw hm ht (lt_add_of_pos_right _ hz) hsu.1).2
  change M.pinH (t-z) m n ≤ _ ∧ _ ≤ M.pinH (t+z) m n + ε
  rw [pinH_eq,pinH_eq]
  constructor
  · apply (mul_le_mul_iff_right₀ hz).mp
    have hx := M.tangent_F hl ht (M.left_max ht)
    linarith only [he,hx,hl₀,hm₁,hp,hc,mul_le_mul_of_nonneg_left hst.2 hz.le]
  · apply (mul_le_mul_iff_right₀ hz).mp
    have hx := M.tangent_F hr' ht (M.right_max ht)
    linarith only [he',hx,hr₀,hm₁,hp,hc,mul_le_mul_of_nonneg_left hsu.2 hz.le]

end SBM
end Visibility
