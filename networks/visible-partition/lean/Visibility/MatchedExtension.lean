module
public import Visibility.RankExtension

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open NoFinest
variable {A L C : Type*} [Fintype A] [Fintype L] [Fintype C] {P : Mother A}
    {M : SBM L} {π : L → A} {t : ℝ}

theorem extend_shape [DecidableEq C] (σ : Grouping L C) (ht : 0 < t)
    (he : M.Equitable σ) (hs : SameShape (M.quotient σ) t P.parent 1) :
    ∃ ρ, Extension P (M.effective (Equiv.refl L) ht) ρ := by
  obtain ⟨e,hp,hk⟩ := hs
  have h₁ (f : A → ℝ) : M.prior.expect (fun i => f (e (σ.val i))) = P.prior.expect f := by
    rw [prior_class σ M (fun a => f (e a))]
    apply Fintype.sum_equiv e
    intro i
    have hi : (M.coarsePrior σ).weight i = P.prior.weight (e i) := hp i
    rw [hi]
  refine ⟨e ∘ σ.val,⟨h₁,fun i f => ?_⟩⟩
  change M.prior.expect (fun j => (t*M.kernel i j)*f (e (σ.val j))) = _
  rw [← h₁]
  simp only [mul_assoc,expect_mul_left,Function.comp_apply]
  rw [row_class σ M i (fun a => f (e a)),
    prior_class σ M (fun a => P.w (e a)*f (e a)),expect,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : t*(M.quotient σ).kernel (σ.val i) j = P.w (e (σ.val i))*P.w (e j) := by
    rw [hk,one_mul]
    rfl
  rw [(M.equitable_iff σ).mp he i j]
  linarith only [congrArg (fun x => x*((M.coarsePrior σ).weight j*f (e j))) hj]

theorem extend_matches (ht : 0 < t) (hs : M.Matches P.parent t) :
    ∃ ρ, Extension P (M.effective (Equiv.refl L) ht) ρ := by
  obtain ⟨k,σ,hσ⟩ := M.classes_exist (M.leftLaw t).val
  exact extend_shape σ ht (M.classes_equitable σ ht (M.left_max ht).1 hσ)
    ((SBM.matches_iff (P := P.parent) M σ ht hσ).mp hs)

theorem transfer_decision (ht : 0 < t) {E : Test}
    (h : Negative (observe (M.effective (Equiv.refl L) ht) 1) E ∨
      Positive (observe (M.effective (Equiv.refl L) ht) 1) E) :
    Negative (observe M t) E ∨ Positive (observe M t) E := by
  simpa only [Negative,Positive,Vanishes,observe,SBM.effective_graph] using h

end Weighted
end Visibility
