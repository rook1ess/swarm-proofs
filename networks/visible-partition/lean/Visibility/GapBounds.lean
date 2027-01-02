module
public import Visibility.SideBudget

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace FieldParameters
open Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {T c : ℝ}
    {Y Z : Type} [Fintype Y] [Fintype Z] (P : FieldParameters M T c Z)
    (W : Side L Y) {t : ℝ} {n : ℕ} [NeZero n]

theorem base_lower (sm : Small (t/n) P.b) : W.cost M.centre ≤ P.value W t n := by
  have hu := fun a i => (P.box a i).2
  have h (k : ℕ) : W.density M t P.m n ≤ (W.rounds P.U k).density M t P.m n := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((W.rounds P.U k).density_mono M P.U sm hu P.m)
  apply (W.density_base M sm hu P.hm).trans
  apply le_trans ((uniform (Fin P.r)).expect_const _).symm.le
  exact expect_mono _ fun i => h i.val

omit [DecidableEq L] in
theorem base_cap (M : SBM L) (T : ℝ) :
    ∃ B : ℝ, ∀ u ∈ Set.Ioc 0 T, ∀ x : M.Domain, M.potential u x.val ≤ B := by
  obtain ⟨B,h⟩ := (isCompact_univ (X := M.Band T)).exists_bound_of_continuousOn
    (M.joint_value_cont T).continuousOn
  refine ⟨B,fun u hu x => ?_⟩
  exact (le_abs_self _).trans (h (⟨u,hu.1.le,hu.2⟩,x) (Set.mem_univ _))

theorem gap_bound {B : ℝ} (hB : ∀ u ∈ Set.Ioc 0 T, ∀ x : M.Domain, M.potential u x.val ≤ B)
    (hc : 0 < c) (ht : t ∈ Set.Ioc 0 T) (sm : Small (t/n) P.b) (x : M.Domain) :
    P.gap W n t x ≤ B + Fintype.card L := by
  have hw := W.potential_le M ht.1.le x
  have hl := P.base_lower W sm
  unfold gap
  linarith [mul_pos hc ht.1,hB t ht x]

omit [DecidableEq L] in
theorem endpoint_bound (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T ∧ ∀ t ∈ Set.Ioc 0 a, ∀ x : M.Domain,
      W.potential M t x.val ≤ W.cost M.centre + ε := by
  let f := fun z : M.Band T => W.potential M z.1.val z.2.val - W.cost M.centre
  let g := fun z : M.Band T => z.1.val
  have hf : Continuous f := (W.potential_joint M T).sub continuous_const
  have hg : Continuous g := continuous_subtype_val.comp continuous_fst
  have hz (z : M.Band T) (_ : z ∈ Set.univ) (h : g z = 0) : f z ≤ 0 := by
    unfold g at h
    unfold f
    rw [h,W.zero_potential,sub_self]
  obtain ⟨C,hC,h⟩ := compact_penalty isClosed_univ hf hg (fun z _ => z.1.property.1)
    hz (half_pos hε)
  refine ⟨min T (ε/2/C),lt_min hT (by positivity),min_le_left _ _,fun t ht x => ?_⟩
  have h₁ := h (⟨t,ht.1.le,ht.2.trans (min_le_left _ _)⟩,x) (Set.mem_univ _)
  change W.potential M t x.val - W.cost M.centre ≤ ε/2 + C*t at h₁
  have h₂ := (le_div_iff₀ hC).mp (ht.2.trans (min_le_right _ _))
  linarith

end FieldParameters
end Visibility
