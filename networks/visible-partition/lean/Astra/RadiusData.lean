module

public import Astra.LowerMoment

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

omit [DecidableEq L] [Nontrivial L] in
theorem component_range (x : Msg L) (i : L) : x.val i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨x.property.1 i,?_⟩
  exact (Finset.single_le_sum (f := x.val) (fun a _ => x.property.1 a)
    (Finset.mem_univ i)).trans_eq x.property.2

omit [DecidableEq L] in
theorem radius_sum (x : Msg L) :
    ∑ i, bias i x^2 = qreal L*radius x := by
  rw [radius,expect_uniform]
  exact (mul_div_cancel₀ _ (qpos L).ne').symm

omit [DecidableEq L] in
theorem radius_pos (x : Msg L) : 0 ≤ radius x :=
  nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans_eq
    (radius_sum x)) (qpos L)

omit [DecidableEq L] in
theorem bias_sum (x : Msg L) : ∑ i, x.val i*bias i x = radius x := by
  apply mul_left_cancel₀ (qpos L).ne'
  rw [Finset.mul_sum,← radius_sum]
  have he (i : L) : qreal L*(x.val i*bias i x) = bias i x^2+bias i x := by
    unfold bias; ring
  simp only [he,Finset.sum_add_distrib,bias_total,add_zero]

omit [DecidableEq L] in
theorem radius_eq (x : Msg L) : radius x = qreal L*(∑ i, x.val i^2)-1 := by
  have he (i : L) : x.val i*bias i x = qreal L*x.val i^2-x.val i := by unfold bias; ring
  rw [← bias_sum]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,x.property.2]

omit [DecidableEq L] [Nontrivial L] in
theorem sum_sq_one (x : Msg L) : (∑ i, x.val i^2) ≤ 1 := by
  apply le_trans _ x.property.2.le
  exact Finset.sum_le_sum fun i _ => by
    rw [sq]; exact mul_le_of_le_one_right (component_range x i).1 (component_range x i).2

def offRadius (x : Msg L) := radius x - ∑ i, x.val i^2*bias i x

omit [DecidableEq L] in
theorem offRadius_le (x : Msg L) : |offRadius x| ≤ radius x := by
  have he : qreal L*(∑ i, x.val i^2*bias i x) =
      (∑ i, x.val i*(bias i x)^2) + radius x := by
    rw [Finset.mul_sum,← bias_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold bias; ring
  have hl : 0 ≤ ∑ i, x.val i*bias i x^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (x.property.1 i) (sq_nonneg _)
  have hh : (∑ i, x.val i*bias i x^2) ≤ qreal L*radius x := by
    rw [← radius_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (component_range x i).2
  rw [offRadius,abs_le]
  have hi := mul_nonneg (qlarge L).le (radius_pos x)
  constructor <;> apply le_of_mul_le_mul_left _ (qpos L) <;>
    linarith only [hl,he,hh,hi,radius_pos x]

theorem offRadius_sum (x : Msg L) :
    (∑ i, ∑ j, if i = j then 0 else x.val i*x.val j*(bias i x+bias j x)) = 2*offRadius x := by
  have he (i j) : (if i = j then 0 else x.val i*x.val j*(bias i x+bias j x)) =
      x.val i*bias i x*x.val j+x.val i*(x.val j*bias j x)-
        (if i = j then 2*(x.val i^2*bias i x) else 0) := by
    by_cases h : i = j
    · subst j; simp; ring
    rw [ite_eq_right h,ite_eq_right h]; ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,Fintype.sum_ite_eq,
    ← Finset.mul_sum,x.property.2,mul_one,bias_sum,← Finset.sum_mul,offRadius]
  ring

end Astra
