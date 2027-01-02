module
public import Visibility.DensityDissipation
public import Visibility.EntropyVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor Function Real Astra.Binary Dissipation
namespace SBM
variable {L U : Type*} [Fintype L] [Fintype U] (M : SBM L) (N : SBM U)
  {n : ℕ} {t s u d b : ℝ}

open Pin
variable {K : ℝ}

def odeConstant (K d b s : ℝ) :=
  4*exp (2*(K+1)) * ((1+8*exp (2*s*b^2/d)) *
    (8*(multiplier (2*b/(d/2))*s)))

theorem ode_constant_pos (K : ℝ) (hd : 0 < d) (hu : d ≤ 1) (hb : 1 ≤ b) (hs : 0 < s) :
    0 < odeConstant K d b s := by
  have hm := multiplier_pos ((one_le_div (half_pos hd)).mpr (show d/2 ≤ 2*b by linarith))
  unfold odeConstant; positivity

theorem loss_nonneg (ht : 0 < t) (hd : 0 < d)
    (hm : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hn : ∀ a i, N.kernel a i ∈ Set.Icc d b) (sm : Small (t/n) b) :
    0 ≤ M.lossRate N n t :=
  Dissipation.nonneg (M.interior hd hm sm) (N.interior hd hn sm) ht

theorem relative_mono (ht : 0 < t) (hs : t ≤ s) (hd : 0 < d)
    (hm : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hn : ∀ a i, N.kernel a i ∈ Set.Icc d b) (h : 0 < (n:ℝ)) (sm : Small (s/n) b) :
    M.relative N n t ≤ M.relative N n s := by
  have hv (u) (hu : u ∈ Set.Icc t s) : Small (u/n) b :=
    sm.reduce (div_pos (ht.trans_le hu.1) h) (div_le_div_of_nonneg_right hu.2 h.le)
  exact slope_mono (f := M.relative N n) (df := M.lossRate N n) hs
    (fun u hu => M.relative_deriv N hd hm hn (hv u hu))
    (fun u hu => M.loss_nonneg N (ht.trans hu.1) hd hm hn (hv u (Set.Ioo_subset_Icc_self hu)))

theorem relative_ode (ht : 0 < t) (hs : t ≤ s)
    (hd : 0 < d) (hu : d ≤ 1)
    (hm : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hn : ∀ a i, N.kernel a i ∈ Set.Icc d b) (sm : Small (t/n) b)
    (hK : 0 ≤ K) (hk : N.relative M n t ≤ K) (hr : 2 ≤ M.relative N n t) :
    M.relative N n t ^ 2 ≤ odeConstant K d b s * M.lossRate N n t := by
  have hP := M.interior hd hm sm
  have hQ := N.interior hd hn sm
  have hb := sm.top
  have hr' : 1 ≤ 2*b/(d/2) := (one_le_div (half_pos hd)).mpr (by linarith)
  have hl := multiplier_pos hr'
  have hgrad := gradient_bound hP hQ hr' ht (M.law_ratio N hd hm hn sm) (N.law_ratio M hd hn hm sm)
  have hr0 := M.loss_nonneg N ht hd hm hn sm
  rw [N.relative_eq M hP] at hk
  rw [M.relative_eq N hQ] at hr ⊢
  let F := logRatio (M.law n t) (N.law n t)
  have hv := M.poincare hd hm sm F
  have he : 1+8*exp (2*t*b^2/d) ≤ 1+8*exp (2*s*b^2/d) := by gcongr
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl.le) hr0)
  have h₂ := hgrad.trans h₁
  have hg : 0 ≤ (M.law n t).expect (Dissipation.gradient F) :=
    expect_nonneg _ (gradient_nonneg F)
  apply (reverse_variance hP hQ hK hk hr).trans
  apply le_trans (mul_le_mul_of_nonneg_left hv (by positivity)) _
  rw [odeConstant,mul_assoc (4*_),mul_assoc (1+_),mul_assoc 8]
  exact mul_le_mul_of_nonneg_left (mul_le_mul he (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    (by positivity) (by positivity)) (by positivity)

end SBM
end Visibility
