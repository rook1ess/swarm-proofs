module

public import Astra.LowerMoment

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

theorem three_other (h : Invariant μ) {a b c : L} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (qreal L-2)*third μ a b c = 2*skew μ := by
  have he (i : L) : third μ a b i = third μ a b c +
      (if a = i then -skew μ-third μ a b c else 0) +
      (if b = i then -skew μ-third μ a b c else 0) := by
    by_cases ha : a = i
    · subst i
      rw [third_swap μ a b a,third_sym h,C_other hab]
      simp [Ne.symm hab]
    by_cases hb : b = i
    · subst i
      rw [third_rotate μ a b b,third_sym h,C_other hab.symm]
      simp [hab]
    have hv := third_invariant h (swap c i) a b c
    rw [swap_apply_of_ne_of_ne hac ha,swap_apply_of_ne_of_ne hbc hb,swap_apply_left] at hv
    simp [ha,hb,hv]
  have ht := third_total μ a b
  rw [Finset.sum_congr rfl (fun i _ => he i)] at ht
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at ht
  unfold qreal
  linarith only [ht]

theorem third_off (hq : 5 ≤ qreal L) (h : Invariant μ) {a b : L} (hab : a ≠ b) (c : L) :
    third μ a b c = -(skew μ/(qreal L-2))*(C a c+C b c) := by
  have hp : 0 < qreal L-2 := by linarith
  apply mul_left_cancel₀ hp.ne'
  by_cases ha : a = c
  · subst c
    rw [third_swap μ a b a,third_sym h,C_same,C_other hab,C_other hab.symm]
    field_simp; ring
  by_cases hb : b = c
  · subst c
    rw [third_rotate μ a b b,third_sym h,C_same,C_other hab,C_other hab.symm]
    field_simp; ring
  rw [three_other h hab ha hb,C_other ha,C_other hb]
  field_simp; ring

namespace Sym
variable (S : Sym L)

def pairFactor (μ : Law L) := S.r^2*(sqSignal μ-S.r*(skew μ/(qreal L-2)))

theorem pairFactor_bound (hq : 5 ≤ qreal L) (h : Invariant μ) :
    |S.pairFactor μ| ≤ 3*(S.r^2*sqSignal μ) := by
  have hh := signal_nonneg μ
  have ha : |skew μ/(qreal L-2)| ≤ 2*sqSignal μ := by
    rw [abs_div,abs_of_pos (show 0 < qreal L-2 by linarith),div_le_iff₀ (by linarith)]
    exact (skew_bound h).trans (by nlinarith)
  have he : |S.r*(skew μ/(qreal L-2))| ≤ 2*sqSignal μ := by
    rw [abs_mul,abs_of_pos S.hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) S.hr.2.le).trans ha
  rw [pairFactor,abs_mul,abs_of_nonneg (sq_nonneg S.r)]
  have hb := abs_sub (sqSignal μ) (S.r*(skew μ/(qreal L-2)))
  rw [abs_of_nonneg hh] at hb
  exact (mul_le_mul_of_nonneg_left (hb.trans (add_le_add_right he _))
    (sq_nonneg S.r)).trans_eq (by ring)

theorem pair_moment (hq : 5 ≤ qreal L) (h : Invariant μ) (hm : Centered μ)
    {a b : L} (hab : a ≠ b) (c : L) :
    (∫ y, (S.row c y-1)*(S.row a y*S.row b y) ∂μ.toMeasure) =
      S.pairFactor μ*(C a c+C b c) := by
  have hi := S.row_triple hm a b c 1
  rw [one_mul,three,two,two,two,second_sym h,second_sym h,second_sym h,third_off hq h hab] at hi
  have hj := S.row_cross hm a b
  rw [second_sym h] at hj
  have he (y) : (S.row c y-1)*(S.row a y*S.row b y) =
      S.row a y*S.row b y*S.row c y-S.row a y*S.row b y := by ring
  simp_rw [he]
  rw [integral_sub (compact_int (f := fun y => S.row a y*S.row b y*S.row c y)
    (((S.row_cont a).mul (S.row_cont b)).mul (S.row_cont c)))
    (compact_int (f := fun y => S.row a y*S.row b y) ((S.row_cont a).mul (S.row_cont b)))]
  unfold pairFactor
  linarith only [hi,hj]

end Sym
end Astra
