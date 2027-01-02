module
public import Visibility.SmoothingTheorem
public import Visibility.RegularRecovery

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open MeasureTheory Real Ordered
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {t : ℝ} {k : ℕ}
  (h : ¬ Rich M)


include h

theorem rank_one_row (a b i : L) :
    M.degree b * M.kernel a i = M.degree a * M.kernel b i := by
  rw [degree,degree,expect,expect,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,mul_assoc,mul_comm (M.kernel b j),mul_comm (M.kernel a j)]
  exact congrArg (M.prior.weight j * ·)
    (by_contra fun he => h ⟨a,b,i,j,fun e => he (e.trans (mul_comm _ _))⟩)

theorem rank_one_twins : M.DegreesSeparate := by
  intro a b he
  ext i
  apply mul_left_cancel₀ (M.degree_pos b).ne'
  exact (M.rank_one_row h a b i).trans (by rw [he])

theorem rank_one_field (a b : L) (u : Msg L) :
    M.field a u = M.field b u/M.degree b*M.degree a := by
  apply mul_left_cancel₀ (M.degree_pos b).ne'
  rw [← mul_assoc (M.degree b) (_/_),mul_div_cancel₀ _ (M.degree_pos b).ne',mul_comm _ (M.degree a)]
  simp only [field,linearTest,Finset.mul_sum,← mul_assoc,M.rank_one_row h a b]

theorem rank_one_relation (hm : M.HasPrior μ) : M.relation μ = Setoid.ker M.degree := by
  apply Setoid.ext
  intro a b
  change M.Same μ a b ↔ M.degree a = M.degree b
  refine ⟨M.same_degree hm,fun he v _ => ?_⟩
  rw [field,field,M.rank_one_twins h a b he]

theorem rank_one_relations (t : ℝ) :
    M.leftRel t = Setoid.ker M.degree ∧ M.nowRel t = Setoid.ker M.degree :=
  ⟨M.rank_one_relation h (M.leftLaw t).property,M.rank_one_relation h (M.rightLaw t).property⟩

theorem rank_one_splits : Splits M.leftRel = ∅ ∧ Splits M.nowRel = ∅ := by
  rw [← M.same_splits,and_self]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨ht,ht'⟩
  exact ht' (t/2) (2*t) (by linarith) (by linarith) (by linarith)
    ((M.rank_one_relations h _).1.trans (M.rank_one_relations h _).1.symm)

end SBM
end Visibility
