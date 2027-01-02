module
public import Visibility.IntervalTransfer
public import Visibility.DegreeScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C D : Type*} [Fintype L] [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
    (M : SBM L) (π : Grouping L C) (ρ : Grouping L D) {t : ℝ}

theorem energy_signal {μ : Law L} (ht : 0 < t) (hm : M.Fixed t μ) (hc : M.Classes π μ)
    (f : L → ℝ) : 0 < energy f μ ↔ M.Signal π f := by
  have h := M.moment_zero_iff π ht hm hc f
  rw [lt_iff_le_and_ne, and_iff_right (energy_nonneg f μ),ne_comm,ne_eq,energy,h]
  simp only [Signal,not_forall,Ne]

variable [DecidableEq L]

/-- Graph conclusions from two analytic inputs. High-probability sufficiency
still needs a construction without the pins. -/
theorem graph_criterion (ht : 0 < t) (hs : M.PosteriorSupport t) (hr : M.RootError t)
    (hl : M.Classes π (M.leftLaw t).val) (hw : M.Classes ρ (M.rightLaw t).val)
    (f : L → ℝ) :
    (M.High t f → M.Signal π f) ∧
    (M.Mean t f ↔ M.Signal ρ f) ∧
    (¬ M.Signal ρ f ↔ M.Invisible t f) ∧
    (¬ M.Signal π f → M.Signal ρ f → M.Intermediate t f) := by
  have ho := M.energy_signal π ht (M.left_max ht).1 hl f
  have hq := M.energy_signal ρ ht (M.right_max ht).1 hw f
  have hm := (M.right_iff hs ht hr f).trans hq
  refine ⟨fun h => ho.mp (M.left_necessary hs ht hr f h),hm,⟨fun h => ?_,
    fun h h' => h.not_mean _ _ _ (hm.mpr h')⟩,fun h h' => ?_⟩
  · apply M.invisible_of_support hs f
    exact le_antisymm (le_of_not_gt fun hp => h (hq.mp hp)) (energy_nonneg _ _)
  · apply M.between_case hs ht hr f _ (hq.mpr h')
    exact le_antisymm (le_of_not_gt fun hp => h (ho.mp hp)) (energy_nonneg _ _)

theorem left_no_pair (ht : 0 < t) (hs : M.PosteriorSupport t) (hr : M.RootError t)
    {a b : L} (he : (M.leftRel t).r a b) : ¬ M.Separates t a b := by
  obtain ⟨m,π,hπ⟩ := M.classes_exist (M.leftLaw t).val
  intro h
  have hh := M.left_necessary hs ht hr _ ((M.separates_iff t a b).mp h)
  exact ((M.contrast_signal π a b).mp
    ((M.energy_signal π ht (M.left_max ht).1 hπ _).mp hh)) ((hπ a b).mpr he)

end SBM
end Visibility
