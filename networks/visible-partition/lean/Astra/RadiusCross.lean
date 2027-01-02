module

public import Astra.RadiusData
public import Astra.OffDiagonal

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

omit [Nontrivial L] in
theorem average_C (x : Msg L) (i : L) : ∑ j, x.val j*C i j = bias i x := by
  simp [C,mul_sub,Finset.sum_sub_distrib,x.property.2,bias]
  ring

namespace Sym
variable (S : Sym L)

omit [DecidableEq L] [Nontrivial L] in
theorem link_deviation (x y : Msg L) :
    S.link x y - 1 = ∑ c, x.val c*(S.row c y-1) := by
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,x.property.2,S.link_rows]

def offTest (x : Msg L) (i j : L) (y : Msg L) :=
  if i = j then 0 else x.val i*x.val j*((S.link x y-1)*(S.row i y*S.row j y))

omit [Nontrivial L] in
theorem offTest_cont (x : Msg L) (i j : L) : Continuous (S.offTest x i j) := by
  unfold offTest
  split
  · exact continuous_const
  exact continuous_const.mul (((S.link_cont_right x).sub continuous_const).mul
    ((S.row_cont i).mul (S.row_cont j)))

theorem offTest_mean (hq : 5 ≤ qreal L) (h : Invariant μ) (hm : Centered μ) (x : Msg L) (i j : L) :
    (∫ y, S.offTest x i j y ∂μ.toMeasure) =
      S.pairFactor μ * (if i = j then 0 else x.val i*x.val j*(bias i x+bias j x)) := by
  by_cases he : i = j
  · simp [offTest,he]
  have hh (y : Msg L) : S.offTest x i j y =
      x.val i*x.val j*∑ c, x.val c*((S.row c y-1)*(S.row i y*S.row j y)) := by
    rw [offTest,ite_eq_right he,S.link_deviation,Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [hh]
  have hi (c : L) : Integrable (fun y => x.val c*((S.row c y-1)*(S.row i y*S.row j y))) μ.toMeasure :=
    compact_int (continuous_const.mul (((S.row_cont c).sub continuous_const).mul
      ((S.row_cont i).mul (S.row_cont j))))
  rw [integral_const_mul,integral_finsetSum _ (fun c _ => hi c),ite_eq_right he]
  simp only [integral_const_mul,S.pair_moment hq h hm he]
  simp_rw [mul_left_comm (x.val _) (S.pairFactor μ),mul_add (x.val _)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,average_C,average_C]
  ring

def offTotal (x y : Msg L) := ∑ i, ∑ j, S.offTest x i j y

omit [Nontrivial L] in
theorem offTotal_cont (x : Msg L) : Continuous (S.offTotal x) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => S.offTest_cont x i j

theorem offTotal_mean (hq : 5 ≤ qreal L) (h : Invariant μ) (hm : Centered μ) (x : Msg L) :
    (∫ y, S.offTotal x y ∂μ.toMeasure) ≤ 6*(S.r^2*sqSignal μ)*radius x := by
  have hi (i j : L) := compact_int (μ := μ.toMeasure) (S.offTest_cont x i j)
  have hj (i : L) := compact_int (μ := μ.toMeasure)
    (continuous_finsetSum Finset.univ fun j _ => S.offTest_cont x i j)
  unfold offTotal
  rw [integral_finsetSum _ (fun i _ => hj i)]
  simp only [integral_finsetSum _ (fun j _ => hi _ j),S.offTest_mean hq h hm,← Finset.mul_sum,
    offRadius_sum]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul (S.pairFactor_bound hq h) (mul_le_mul_of_nonneg_left (offRadius_le x)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)
    (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (signal_nonneg μ)))).trans_eq (by ring)

end Sym
end Astra
