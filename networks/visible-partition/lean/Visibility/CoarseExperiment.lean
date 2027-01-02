module
public import Visibility.Quotient
public import Visibility.Mixture

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {n : ℕ}

def insideClass (π : Grouping L C) (c : C) (a : L) :=
  if π.val a = c then a else Function.surjInv π.property c

omit [Fintype L] [Fintype C] in
theorem inside_class (c : C) (a : L) : π.val (insideClass π c a) = c := by
  unfold insideClass
  split
  · assumption
  · exact Function.surjInv_eq π.property c

theorem within_inside (c : C) (f : L → ℝ) :
    (M.within π c).expect (fun a => f (insideClass π c a)) = (M.within π c).expect f := by
  unfold expect
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : π.val a = c
  · simp only [insideClass,ite_eq_left h]
  · simp [within,part,h]

theorem row_centered (he : M.Equitable π) (c d : C) (a : L) :
    (M.within π d).expect (fun b => M.kernel (insideClass π c a) (insideClass π d b)) =
      (M.quotient π).kernel c d := by
  rw [M.within_inside π d (M.kernel (insideClass π c a)),M.row_eq]
  exact ((M.quotient_row π he (insideClass π c a) d).symm.trans
    (by rw [inside_class]))

def disintegrated (c : Labels n C) := pi (fun i => M.within π (c i))

def projectLabels (π : Grouping L C) (c : Labels n C) (x : Labels n L) :=
  fun i => insideClass π (c i) (x i)

theorem project_mean (c : Labels n C) (f : Labels n L → ℝ) :
    (M.disintegrated π c).expect (fun x => f (projectLabels π c x)) =
    (M.disintegrated π c).expect f := by
  unfold expect
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, π.val (x i) = c i
  · have he : projectLabels π c x = x :=
      funext fun i => ite_eq_left (h i)
    simp only [he]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have he : (M.disintegrated π c).weight x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (show (M.within π (c i)).weight (x i) = 0 by
        simp [within,part,hi])
    rw [he,zero_mul,zero_mul]

theorem lifted_prior :
    (M.coarsePrior π).output (M.within π) = M.prior := by
  apply weights_ext
  intro a
  classical
  have hh := M.split_prior π (fun x => if x = a then 1 else 0)
  have he (q : FiniteLaw L) : q.expect (fun x => if x = a then 1 else 0) = q.weight a := by
    simp [expect,mul_ite]
  simp only [he] at hh
  exact hh

theorem lifted_iid (n : ℕ) :
    ((M.quotient π).iid n).output (M.disintegrated π) = M.iid n := by
  have he := pi_output (fun _ : Fin n => M.coarsePrior π) (fun _ => M.within π)
  simp only [M.lifted_prior] at he
  exact he

def conditionalGraph (t : ℝ) (c : Labels n C) :=
  (M.disintegrated π c).output fun x => M.channel t (projectLabels π c x)

theorem conditional_law (n : ℕ) (t : ℝ) :
    ((M.quotient π).iid n).output (M.conditionalGraph π t) = M.law n t := by
  rw [Model.law,← M.lifted_iid π n,output_assoc]
  congr 1
  funext c
  apply weights_ext
  intro g
  exact M.project_mean π c (fun x => (M.channel t x).weight g)

end SBM
end Visibility
