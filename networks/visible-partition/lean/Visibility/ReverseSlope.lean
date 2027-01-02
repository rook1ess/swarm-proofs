module
public import Visibility.DensityODE

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open NoiseFloor Function Real Astra.Binary Dissipation
namespace SBM
variable {L U : Type*} [Fintype L] [Fintype U] (M : SBM L) (N : SBM U)
  {n : ℕ} {t s u d b : ℝ}

theorem reciprocal_bound {K : ℝ} {F G : ℝ → ℝ} (hK : 0 < K) (hs : t < s)
    (hp : ∀ u ∈ Set.Icc t s, 0 < F u)
    (hd : ∀ u ∈ Set.Icc t s, HasDerivAt F (G u) u)
    (hr : ∀ u ∈ Set.Icc t s, F u ^ 2 ≤ K*G u) :
    F t ≤ K/(s-t) := by
  have hv (u) (hu : u ∈ Set.Icc t s) :
      HasDerivAt (fun z => (F z)⁻¹) (-G u / F u^2) u := (hd u hu).inv (hp u hu).ne'
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun u => (F u)⁻¹)
    (fun u => -G u/F u^2) hs (fun u hu => (hv u hu).continuousAt.continuousWithinAt)
    (fun u hu => hv u (Set.Ioo_subset_Icc_self hu))
  have hz' := Set.Ioo_subset_Icc_self hz
  have hx := hp z hz'
  have ht' := hp t (Set.left_mem_Icc.mpr hs.le)
  have hs' := hp s (Set.right_mem_Icc.mpr hs.le)
  have h₁ : -G z/F z^2 ≤ -1/K := by
    rw [div_le_div_iff₀ (by positivity) hK]
    linarith [hr z hz']
  rw [he,div_le_div_iff₀ (sub_pos.mpr hs) hK] at h₁
  have h₂ : s-t ≤ (F t)⁻¹*K := by
    linarith [mul_pos (inv_pos.mpr hs') hK]
  rw [le_div_iff₀ (sub_pos.mpr hs)]
  rwa [inv_mul_eq_div,le_div_iff₀ ht',mul_comm] at h₂

theorem reverse_bound {K : ℝ} (ht : 0 < t) (hs : t < s)
    (hd : 0 < d) (hu : d ≤ 1)
    (hm : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hn : ∀ a i, N.kernel a i ∈ Set.Icc d b) (h : 0 < (n:ℝ)) (sm : Small (s/n) b)
    (hK : 0 ≤ K) (hk : N.relative M n s ≤ K) :
    M.relative N n t ≤ max 2 (odeConstant K d b s/(s-t)) := by
  by_cases hx : M.relative N n t ≤ 2
  · exact hx.trans (le_max_left ..)
  have hv (u) (hr : u ∈ Set.Icc t s) : Small (u/n) b :=
    sm.reduce (div_pos (ht.trans_le hr.1) h) (div_le_div_of_nonneg_right hr.2 h.le)
  have hy (u) (hr : u ∈ Set.Icc t s) : 2 ≤ M.relative N n u :=
    (not_le.mp hx).le.trans (M.relative_mono N ht hr.1 hd hm hn h (hv u hr))
  apply le_trans _ (le_max_right ..)
  exact reciprocal_bound (F := M.relative N n) (G := M.lossRate N n)
    (ode_constant_pos K hd hu sm.top (ht.trans hs)) hs
    (fun u hr => lt_of_lt_of_le two_pos (hy u hr))
    (fun u hr => M.relative_deriv N hd hm hn (hv u hr))
    (fun u hr => M.relative_ode N (ht.trans_le hr.1) hr.2 hd hu hm hn (hv u hr) hK
      ((N.relative_mono M (ht.trans_le hr.1) hr.2 hd hn hm h sm).trans hk) (hy u hr))

end SBM
end Visibility
