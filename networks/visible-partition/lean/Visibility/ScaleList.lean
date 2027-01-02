module
public import Visibility.UniversalList

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Net Pin
variable {L : Type*} [Fintype L] (M : SBM L) {n j : ℕ} [NeZero n] {s : ℝ}

theorem effective_intensity (hs : 0 < s) (h : Mark (Fin n)) (x : Labels n L) (i : L) :
    (M.effective (Equiv.refl L) hs).intensity h x i = s*M.intensity h x i := by
  rw [intensity,intensity,← expect_mul_left]
  apply expect_congr
  intro a
  simp only [effective,Equiv.refl_symm,Equiv.refl_apply,mul_assoc]

theorem scale_pack (hs : 0 < s) (U : Graph n → Index L n → Mark (Fin n)) (d : ℝ) :
    prob ((M.effective (Equiv.refl L) hs).joint n 1)
        ((M.effective (Equiv.refl L) hs).packEvent j d U) ≤
      prob (M.joint n s) (M.packEvent j (d/s) U) := by
  rw [effective_prob,one_mul]
  apply prob_mono
  rintro z ⟨i,a,ha⟩
  refine ⟨i,a,fun l k hl => ?_⟩
  have h := ha l k hl
  simp only [effective_intensity,← mul_sub,abs_mul,abs_of_pos hs] at h
  exact (div_le_iff₀' hs).mpr h

theorem proposals_good [DecidableEq L] (hs : 0 < s) (π : Grouping L (Fin j))
    (hl : M.Classes π (M.leftLaw s).val) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      1 - prob (M.joint n s) (M.packEvent j d (proposals L j)) ≤ ε := by
  obtain ⟨d,hd,h⟩ := (M.effective (Equiv.refl L) hs).net_pack _
    (M.effective_classes (Equiv.refl L) hs π hl)
  refine ⟨d/s,div_pos hd hs,fun ε hε => ?_⟩
  filter_upwards [h ε hε] with k hk
  intro inst
  exact (sub_le_sub_left (M.scale_pack (j := j) hs (proposals L j) d) 1).trans hk

end SBM
end Visibility
