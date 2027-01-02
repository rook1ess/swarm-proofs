module
public import Visibility.ResponseGap
public import Visibility.PosteriorInterval

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] (M : SBM L) (π : Grouping L C) {t : ℝ}

structure Marker (M : SBM L) (π : Grouping L C) (t : ℝ) where
  gap : ℝ
  pos : 0 < gap
  choose : Law L → Mark L
  loss : Law L → ℝ
  cont : Continuous loss
  nonneg : ∀ μ, 0 ≤ loss μ
  zero : ∀ x ∈ M.between t, loss x.val = 0
  bound : ∀ μ p, cross π p → gap ≤ loss μ +
    |M.response (choose μ).val μ p.1 - M.response (choose μ).val μ p.2|

theorem marker_exists (hl : M.Classes π (M.leftLaw t).val) : Nonempty (Marker M π t) := by
  classical
  obtain ⟨δ,hδ,F,hF⟩ := M.response_gap π hl
  obtain ⟨c₀,hc₀,_⟩ := hF (M.leftLaw t) (.refl _)
  have hf : F.Nonempty := ⟨c₀,hc₀⟩
  let T := Finset.univ.filter (cross π)
  let err := fun (c : Mark L) (μ : Law L) (p : L × L) =>
    max (δ - |M.response c.val μ p.1 - M.response c.val μ p.2|) 0
  let penalty := fun c μ => ∑ p ∈ T, err c μ p
  let loss := fun μ => F.inf' hf (fun c => penalty c μ)
  have hc (c) : Continuous (penalty c) := continuous_finsetSum T fun p _ =>
    (continuous_const.sub (((M.response_cont _ p.1).sub (M.response_cont _ p.2)).abs)).max
      continuous_const
  have hcont : Continuous loss := by
    have he : loss = F.inf' hf penalty := by funext μ; rw [Finset.inf'_apply]
    rw [he]
    exact Continuous.finset_inf' hf (fun c _ => hc c)
  choose choice hm he using fun μ => Finset.exists_mem_eq_inf' hf (fun c => penalty c μ)
  have hx (μ) : loss μ = penalty (choice μ) μ := he μ
  have hn (μ) : 0 ≤ loss μ := by
    rw [hx]
    exact Finset.sum_nonneg fun p _ => le_max_right _ _
  refine ⟨⟨δ,hδ,choice,loss,hcont,hn,?_,?_⟩⟩
  · intro x hx'
    obtain ⟨c,hc',h⟩ := hF x hx'.2.1
    apply le_antisymm _ (hn _)
    apply (Finset.inf'_le (fun c => penalty c x.val) hc').trans
    apply le_of_eq
    exact Finset.sum_eq_zero fun p hp => max_eq_right (sub_nonpos.mpr
      (h p (Finset.mem_filter.mp hp).2))
  · intro μ p hp
    have hm' : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
    apply sub_le_iff_le_add.mp
    rw [hx]
    exact (le_max_left _ 0).trans (Finset.single_le_sum (f := err (choice μ) μ)
      (fun i _ => le_max_right _ _) hm')

end SBM
end Visibility
