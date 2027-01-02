module
public import Visibility.EffectiveModel
public import Visibility.TemplateFit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {L J C D : Type*} [Fintype L] [Fintype J] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] {t : ℝ}

def renameClasses (u : C ≃ D) (π : Grouping L C) : Grouping L D :=
  ⟨u ∘ π.val,u.surjective.comp π.property⟩

namespace SBM
variable (M : SBM L) (π : Grouping L C) (e : L ≃ J) (u : C ≃ D) (ht : 0 < t)

omit [Fintype C] [Fintype D] in
theorem move_part (c : C) (a : L) :
    (M.effective e ht).part (regroup e (renameClasses u π)) (u c) (e a) =
    M.part π c a := by
  simp [part,regroup,renameClasses,effective_prior]

theorem move_coarse (c : C) :
    ((M.effective e ht).coarsePrior (regroup e (renameClasses u π))).weight (u c) =
    (M.coarsePrior π).weight c := by
  simp only [coarsePrior]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun a _ => M.move_part π e u ht c a

theorem move_within (c : C) (f : J → ℝ) :
    ((M.effective e ht).within (regroup e (renameClasses u π)) (u c)).expect f =
    (M.within π c).expect (fun a => f (e a)) := by
  rw [expect,← e.sum_comp,expect]
  simp only [within,move_part,move_coarse]

theorem move_kernel (c d : C) :
    ((M.effective e ht).quotient (regroup e (renameClasses u π))).kernel (u c) (u d) =
    t*(M.quotient π).kernel c d := by
  simp only [quotient,move_within,effective_kernel,expect_mul_left]

theorem move_fit {y : Estimate} {n : ℕ} {R : ℝ}
    (h : Fits ((M.effective e ht).quotient (regroup e (renameClasses u π))) 1 y n R) :
    Fits (M.quotient π) t y n R := by
  obtain ⟨v,r,s,hr,hs,he,hp,hk⟩ := h
  refine ⟨u.trans v,r,s,hr,hs,he,fun a => ?_,fun a i => ?_⟩
  · rw [show (M.quotient π).prior.weight a =
      ((M.effective e ht).quotient (regroup e (renameClasses u π))).prior.weight (u a) from
        (M.move_coarse π e u ht a).symm]
    exact hp _
  · have hh := hk (u a) (u i)
    rw [one_mul,M.move_kernel] at hh
    exact hh

end SBM

omit [DecidableEq C] in
theorem Fits.mono {Q : SBM C} {y : Estimate} {n : ℕ} {R S : ℝ}
    (h : Fits Q t y n R) (he : R ≤ S) : Fits Q t y n S := by
  obtain ⟨e,r,s,hr,hs,hd,hp,hk⟩ := h
  exact ⟨e,r,s,hr,hs,hd.trans he,hp,hk⟩

omit [DecidableEq C] in
theorem Fits.size_eq {Q : SBM C} {y : Estimate} {n : ℕ} {R : ℝ}
    (h : Fits Q t y n R) : y.size = Fintype.card C := by
  obtain ⟨e,_⟩ := h
  exact (Fintype.card_fin y.size).symm.trans (Fintype.card_congr e.symm)

end Visibility
