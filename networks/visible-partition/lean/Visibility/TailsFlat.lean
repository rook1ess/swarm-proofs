module
public import Visibility.GroupsTargets
public import Visibility.KernelSegment
public import Visibility.Projection

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A maximizing law also maximizes in the model whose kernel only depends on the
classes of the law. -/

set_option linter.unusedSectionVars false

namespace SBM
section flat
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C] (M : SBM L) (π : Grouping L C)
  {t : ℝ}

theorem flatten_row (a : L) (c : C) : (M.flatten π).row π a c =
    (M.coarsePrior π).weight c*(M.quotient π).kernel (π.val a) c := by
  have h := (M.flatten π).row_eq π a c
  have h' : ((M.flatten π).within π c).expect ((M.flatten π).kernel a) =
      (M.quotient π).kernel (π.val a) c :=
    (M.flatten π).within_const π c _ _ fun b hb => by
      change (M.quotient π).kernel (π.val a) (π.val b) = _
      rw [hb]
  rw [h'] at h
  rw [h]
  exact (mul_div_cancel₀ _ (M.coarse_pos π c).ne').symm

theorem flatten_equitable : (M.flatten π).Equitable π := by
  intro a b he c
  rw [flatten_row,flatten_row,he]

theorem flatten_quotient : (M.flatten π).quotient π = M.quotient π := by
  have h : ((M.flatten π).quotient π).kernel = (M.quotient π).kernel := by
    funext c d
    refine (M.flatten π).within_const π c _ _ fun a ha => ?_
    refine (M.flatten π).within_const π d _ _ fun b hb => ?_
    change (M.quotient π).kernel (π.val a) (π.val b) = _
    rw [ha,hb]
  have ext {N N' : SBM C} (h₁ : N.prior = N'.prior) (h₂ : N.kernel = N'.kernel) : N = N' := by
    obtain ⟨⟨p,k,_,_⟩,_⟩ := N
    obtain ⟨⟨p',k',_,_⟩,_⟩ := N'
    obtain rfl : p = p' := h₁
    obtain rfl : k = k' := h₂
    rfl
  exact ext rfl h

/-- All labels of a class have the same field in the flattened model. -/
theorem flatten_collapses (μ : Law L) : (M.flatten π).Collapses π μ := by
  intro a b h v _
  refine Finset.sum_congr rfl fun c _ => ?_
  change (M.quotient π).kernel (π.val a) (π.val c)*v.val c =
    (M.quotient π).kernel (π.val b) (π.val c)*v.val c
  rw [h]

theorem flatten_F (ht : 0 < t) : (M.flatten π).F t = (M.quotient π).F t := by
  obtain ⟨μ,hμ⟩ := (M.flatten π).attained ht.le
  rw [← M.flatten_quotient π]
  exact (((M.flatten π).value_test π ht (M.flatten_equitable π)).mpr
    ⟨μ,hμ,M.flatten_collapses π μ⟩).symm

theorem flatten_maximizes (ht : 0 < t) {μ : Law L} (hm : M.Maximizes t μ) (hp : M.Classes π μ) :
    (M.flatten π).Maximizes t μ := by
  have he := M.classes_equitable π ht hm.1 hp
  have hc : M.Collapses π μ := fun i j h => (hp i j).mp h
  have hq := M.flatten_quotient π
  have hn := M.flatten_equitable π
  have hr : M.liftLaw π (projection π μ) = μ := M.reconstruct π ht hm.1 hc
  have h₁ : (M.quotient π).HasPrior (projection π μ) := M.projection_prior π hm.1.1
  have h₂ : (M.quotient π).Fixed t (projection π μ) :=
    (M.lift_fixed_iff π he ht.le h₁).mp (by rw [hr]; exact hm.1)
  have h₃ : (M.quotient π).potential t (projection π μ) = (M.quotient π).F t := by
    rw [← M.lift_potential π he,hr,(M.value_test π ht he).mpr ⟨μ,hm,hc⟩]
    exact hm.2
  have hl : (M.flatten π).liftLaw π (projection π μ) = μ := hr
  rw [← hq] at h₁ h₂
  constructor
  · rw [← hl]
    exact ((M.flatten π).lift_fixed_iff π hn ht.le h₁).mpr h₂
  · rw [← hl,(M.flatten π).lift_potential π hn,hq,h₃,M.flatten_F π ht]

end flat

section goal
universe u
variable {L C : Type u} [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]
  [Nonempty L] [Nonempty C]

theorem flat_max (M : SBM L) (π : Grouping L C) : FlatMax M π :=
  fun _ ht _ hm hp => M.flatten_maximizes π ht hm hp

end goal
end SBM
end Visibility
