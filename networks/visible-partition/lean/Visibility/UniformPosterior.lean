module
public import Visibility.UniformBP

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

universe v

omit [DecidableEq L] in
theorem one_site_floor : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, ρ ≤ M.prior.weight a := by
  have : Nonempty L := M.inhabited
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ M.prior.weight Finset.univ_nonempty
  exact ⟨_,M.full a,fun i => ha i (Finset.mem_univ _)⟩

/-- Uniformity over all positive finite side experiments, test functions and
densities in a bounded interval. The old graph has n vertices. -/
theorem uniform_posterior {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Ioc (0:ℝ) T,
      ∀ {Y : Type v} [Fintype Y] (W : Side L Y) (f : C(Msg L,ℝ)), ‖f‖ ≤ 1 →
      (∀ u v, |f u-f v| ≤ distance₁ u v) →
      W.fullEval M (n := n+1) t (fun P => W.discrepancy M t f (emp P) ^ 2) ≤
      K*√(1/n+W.meanDependence M t (n+1)) := by
  obtain ⟨d,b,hd,hb,hw⟩ := M.two_sided_bound
  obtain ⟨ρ,hp,hρ⟩ := one_site_floor M
  have he : (Set.Icc (0:ℝ) T).Nonempty := ⟨0,le_rfl,hT.le⟩
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn he
    (residual_unit_cont M b d hp).continuousOn
  have hs : Continuous (fun t => shiftUnit t b) := by unfold shiftUnit;fun_prop
  obtain ⟨w,_,hw'⟩ := isCompact_Icc.exists_isMaxOn he hs.continuousOn
  let K := max 1 (2*residualUnit M u b d ρ + shiftUnit w b)
  refine ⟨K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [small_eventually hT hb,eventually_gt_atTop (0:ℕ)] with n hsm hn
  have : NeZero n := ⟨hn.ne'⟩
  intro t ht Y _ R f hf hl
  have hr := old_pos ht.1 hsm.1
  have hst : oldDensity n t ≤ t := sub_nonneg.mp (by rw [old_gap]; exact div_nonneg ht.1.le (by positivity))
  have hst' := hst.trans ht.2
  have sm := hsm.2.reduce (div_pos hr hsm.1) (div_le_div_of_nonneg_right hst' hsm.1.le)
  apply (R.full_rate M ht.1 sm hb hd hp hw hρ f hf hl).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_trans _ (le_max_right _ _)
  exact add_le_add (mul_le_mul_of_nonneg_left (hu (show oldDensity n t ∈ Set.Icc (0:ℝ) T from
    ⟨hr.le,hst'⟩)) two_pos.le) (hw' (show t ∈ Set.Icc (0:ℝ) T from ⟨ht.1.le,ht.2⟩))

end Side
end Visibility
