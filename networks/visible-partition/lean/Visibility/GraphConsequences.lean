module
public import Visibility.IntervalTests

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {t : ℝ} (f : L → ℝ)

theorem pinned_floor [DecidableEq L] (ht : 0 < t) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      energy f (M.leftLaw t).val - ε ≤ M.pinned (s n) f m n := by
  have h := M.posterior_support ht s hs (fun μ => 0 - energy f μ)
    (continuous_const.sub (energy_cont f)) (0 - energy f (M.leftLaw t).val)
    (fun x hx => sub_le_sub_left (energy_mono f hx.2.1) _) ε hε
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with m hm hm'
  filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [sample_sub,sample_const _ _ hm' hn',sample_energy] at hn
  linarith

theorem left_mean (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (h : M.Signal π f) : M.Mean t f := by
  classical
  have h₀ := (M.energy_signal π ht (M.left_max ht).1 hl f).mpr h
  obtain ⟨m,hm,h'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (M.pinned_floor f ht (s := fun _ => t) tendsto_const_nhds (half_pos h₀))).exists
  refine (M.mean_pinned t f).mpr ⟨m,hm,_,half_pos h₀,?_⟩
  filter_upwards [h'] with n hn
  linarith

theorem current_invisible (ht : 0 < t) (hr : M.Classes π (M.rightLaw t).val)
    (h : ¬ M.Signal π f) : M.Invisible t f := by
  classical
  apply M.invisible_of_support (M.posterior_support ht) f
  have h₀ := M.energy_signal π ht (M.right_max ht).1 hr f
  exact le_antisymm (le_of_not_gt fun he => h (h₀.mp he)) (energy_nonneg _ _)

theorem current_necessary (ht : 0 < t) (hr : M.Classes π (M.rightLaw t).val)
    (h : M.Mean t f) : M.Signal π f := by
  by_contra hn
  exact (M.current_invisible π f ht hr hn).not_mean _ _ _ h

theorem equal_criteria (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (he : M.leftRel t = M.nowRel t) :
    (M.Mean t f ↔ M.Signal π f) ∧ (M.Invisible t f ↔ ¬ M.Signal π f) := by
  have hr : M.Classes π (M.rightLaw t).val := by
    intro a b
    change π.val a = π.val b ↔ (M.nowRel t).r a b
    rw [← he]
    exact hl a b
  exact ⟨⟨M.current_necessary π f ht hr,M.left_mean π f ht hl⟩,
    fun h hs => h.not_mean _ _ _ (M.left_mean π f ht hl hs),
    M.current_invisible π f ht hr⟩

theorem nonsplit_mean (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (h : t ∉ Splits M.leftRel) :
    (M.Mean t f ↔ M.Signal π f) ∧ (M.Invisible t f ↔ ¬ M.Signal π f) :=
  M.equal_criteria π f ht hl (Classical.byContradiction fun he => h (M.different_split ht he))

theorem no_current_pair [DecidableEq L] (ht : 0 < t)
    {a b : L} (he : (M.nowRel t).r a b) : ¬ M.Separates t a b := by
  obtain ⟨m,ρ,hρ⟩ := M.classes_exist (M.rightLaw t).val
  intro h
  have hm := ((M.separates_iff t a b).mp h).mean _ _ _
  exact ((M.contrast_signal ρ a b).mp (M.current_necessary ρ _ ht hρ hm)) ((hρ a b).mpr he)

end SBM
end Visibility
