module
public import Visibility.Thinning

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

theorem density_sizes {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ B : ℕ × ℕ, ∀ᶠ n : ℕ in atTop, ∃ k m : ℕ,
      n = k+m ∧ B ≤ (k,m) ∧ 0 < k ∧ 0 < m ∧ γ ≤ (m:ℝ)/n ∧ s*n ≤ t*k := by
  have ht := hs.trans hst
  let γ := (t-s)/(4*t)
  have hg : 0 < γ := div_pos (sub_pos.mpr hst) (by positivity)
  have he : γ*(4*t) = t-s := div_mul_cancel₀ _ (by positivity)
  have ht' : 4*γ ≤ 1 := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  refine ⟨γ,hg,fun B => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((B.1:ℝ)+B.2+1)/γ)),eventually_gt_atTop (0:ℕ)] with n hn hn'
  let m := ⌊2*γ*n⌋₊
  let k := n-m
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn'
  have hN := (div_le_iff₀ hg).mp hn
  have hm : (m:ℝ) ≤ 2*γ*n := Nat.floor_le (by positivity)
  have hm' : 2*γ*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ := mul_le_mul_of_nonneg_right ht' hp.le
  have hmn : m ≤ n := by apply Nat.cast_le (α := ℝ) |>.mp; linarith
  have hk : (k:ℝ) = n-m := Nat.cast_sub hmn
  have h₂ : (B.1:ℝ)+1 ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) B.2]
  have h₃ : (B.2:ℝ)+1 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) B.1]
  have hb : B.1+1 ≤ k := by exact_mod_cast h₂
  have hb' : B.2+1 ≤ m := by exact_mod_cast h₃
  refine ⟨k,m,(Nat.sub_add_cancel hmn).symm,⟨by exact Nat.le_of_succ_le hb,
    by exact Nat.le_of_succ_le hb'⟩,by omega,by omega,?_,?_⟩
  · rw [le_div_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) B.1,Nat.cast_nonneg (α := ℝ) B.2]
  · rw [hk]
    linarith only [congrArg (· * (n:ℝ)) he,mul_le_mul_of_nonneg_left hm ht.le,
      mul_pos (sub_pos.mpr hst) hp]

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {s t : ℝ}

theorem thin_opt (ht : 0 < t) (f : L → ℝ) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 0 < u → u ≤ t → M.opt u f ε n ≤ M.opt t f ε n := by
  filter_upwards [M.eventually_valid ht.le] with n hn u hu hut
  have hr : u/t ∈ Set.Icc (0:ℝ) 1 := ⟨(div_pos hu ht).le,(div_le_one ht).mpr hut⟩
  have hh (F : Sample n L → ℝ) : (M.joint n u).expect F =
      (mask (u/t) (Edge n)).expect fun y =>
        (M.joint n t).expect fun z => F (z.1,keep z.2 y) := by
    rw [swap_expect (mask _ _) (M.joint n t),Model.joint,Model.joint,expect_bind,expect_bind]
    apply expect_congr
    intro x
    have he : (fun e => u/t*M.rate t x e) = M.rate u x := by
      funext e
      unfold Model.rate
      field_simp
    have h := mask_mean hr (hn x) (fun g => F (x,g))
    rw [he] at h
    exact h.symm
  rw [opt,wins,prob,hh]
  apply le_trans _ ((mask (u/t) (Edge n)).expect_const _).le
  apply expect_mono
  intro y
  exact M.wins_le t f ε (fun g => M.best u f ε n (keep g y))

end SBM
end Visibility
