module
public import Visibility.HeldPerformance
public import Visibility.HeldDensity

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Holdout

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L)
    {k m : ℕ} [NeZero m] {s t γ ε u : ℝ} {f : L → ℝ}

theorem held_opt (h : u/(↑(k+m:ℕ):ℝ) = s/k) (hγ : 0 < γ)
    (hr : γ ≤ (m:ℝ)/(↑(k+m:ℕ):ℝ)) (hε : 0 < ε) (X : HeldScore k m) :
    prob (M.splitLaw s k m) (fun y => ε < testCorr f X y) ≤ M.opt u f (γ*ε) (k+m) := by
  let A := fun y => ε < testCorr f X y
  have he : prob (M.joint (k+m) u) (fun z => A (observeSample z)) =
      prob (M.splitLaw s k m) A := by
    rw [prob,prob,splitLaw,expect_bind]
    exact M.train_holdout h (fun x y => hit A (x,y))
  rw [← he]
  apply le_trans _ (M.wins_le u f _ (Holdout.full X))
  apply prob_mono
  intro z hz
  rw [full_corr]
  exact (mul_lt_mul_of_pos_left hz hγ).trans_le
    (mul_le_mul_of_nonneg_right hr (hε.trans hz).le)

theorem high_of_held (hs : 0 < s) (hst : s < t) (h : M.Held s f) : M.High t f := by
  obtain ⟨ε,hε,hE⟩ := h
  obtain ⟨γ,hγ,hγ'⟩ := density_sizes hs hst
  apply (M.high_iff t f).mpr
  refine ⟨γ*ε,mul_pos hγ hε,?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hE _ (half_pos hη))
  filter_upwards [hγ' B,M.thin_opt (hs.trans hst) f (γ*ε)] with n hn ht
  obtain ⟨k,m,rfl,hkm,hk,hm,hr,hst'⟩ := hn
  have ik : NeZero k := ⟨hk.ne'⟩
  have im : NeZero m := ⟨hm.ne'⟩
  obtain ⟨X,hX⟩ := @hB (k,m) hkm ik im
  let u := s * (↑(k+m:ℕ):ℝ) / k
  have hu : 0 < u := by unfold u; positivity
  have he : u/(↑(k+m:ℕ):ℝ) = s/k := by unfold u; field_simp
  have hop := ht u hu ((div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr hst')
  have hopt := (M.held_opt (f := f) he hγ hr hε X).trans hop
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [M.opt_le t f (γ*ε) (k+m)]

/-- A single bounded, graph-only score with fixed positive advantage and
probability tending to one for any direction visible from the left. -/
theorem high_left (π : Grouping L C) (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (hf : M.Signal π f) : M.High t f := by
  obtain ⟨v,hv,hvt,h⟩ := M.left_stable ht
  obtain ⟨s,hvs,hst⟩ := exists_between hvt
  obtain ⟨ha,hb⟩ := h s hvs hst
  have hl' : M.Classes π (M.leftLaw s).val := by
    intro i j
    change π.val i = π.val j ↔ (M.leftRel s).r i j
    rw [ha]; exact hl i j
  have hc : M.Classes π (M.rightLaw s).val := by
    intro i j
    change π.val i = π.val j ↔ (M.nowRel s).r i j
    rw [hb]; exact hl i j
  exact M.high_of_held (hv.trans hvs) hst (M.held_performance π (hv.trans hvs) hl' hc hf)

end SBM
end Visibility
