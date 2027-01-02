module
public import Visibility.HeldHigh

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C D : Type*} [Fintype L] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] (M : SBM L) (π : Grouping L C) (ρ : Grouping L D) {t : ℝ}

/-- All three graph conclusions away from a discrepancy of the partitions,
including densities at which the right-hand refinement occurs strictly later. -/
theorem equal_recovery (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (he : M.leftRel t = M.nowRel t) (f : L → ℝ) :
    (M.High t f ↔ M.Signal π f) ∧ (M.Mean t f ↔ M.Signal π f) ∧
    (M.Invisible t f ↔ ¬ M.Signal π f) := by
  have h := M.equal_criteria π f ht hl he
  exact ⟨⟨fun hp => h.1.mp (hp.mean _ _ _),M.high_left π ht hl⟩,h⟩

theorem regular_recovery (ht : 0 < t) (hl : M.Classes π (M.leftLaw t).val)
    (hn : t ∉ Splits M.leftRel) (f : L → ℝ) :
    (M.High t f ↔ M.Signal π f) ∧ (M.Mean t f ↔ M.Signal π f) ∧
    (M.Invisible t f ↔ ¬ M.Signal π f) :=
  M.equal_recovery π ht hl (Classical.byContradiction fun h => hn (M.different_split ht h)) f

theorem pair_sufficient [DecidableEq L] (ht : 0 < t)
    {a b : L} (h : ¬ (M.leftRel t).r a b) : M.Separates t a b := by
  obtain ⟨m,P,hP⟩ := M.classes_exist (M.leftLaw t).val
  rw [separates_iff]
  apply M.high_left P ht hP
  exact (M.contrast_signal P a b).mpr fun he => h ((hP a b).mp he)

theorem regular_pair [DecidableEq L] (ht : 0 < t) (hn : t ∉ Splits M.leftRel) (a b : L) :
    M.Separates t a b ↔ ¬ (M.leftRel t).r a b :=
  ⟨fun hs he => M.nonsplit_no_pair ht hn he hs,M.pair_sufficient ht⟩

/-- The quantitative hypothesis is used where the two partitions differ. `SBM.root_error` proves it
at every positive density. -/
theorem recovery_of_rate (ht : 0 < t) (hR : M.RootError t)
    (hl : M.Classes π (M.leftLaw t).val) (hr : M.Classes ρ (M.rightLaw t).val) (f : L → ℝ) :
    (M.High t f ↔ M.Signal π f) ∧ (M.Mean t f ↔ M.Signal ρ f) ∧
    (¬ M.Signal ρ f ↔ M.Invisible t f) ∧
    (¬ M.Signal π f → M.Signal ρ f → M.Intermediate t f) := by
  classical
  have h := M.graph_criterion π ρ ht (M.posterior_support ht) hR hl hr f
  exact ⟨⟨h.1,M.high_left π ht hl⟩,h.2⟩

end SBM
end Visibility
