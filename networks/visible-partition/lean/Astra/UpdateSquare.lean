module

public import Astra.RadiusCross
public import Astra.Thinning

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

namespace Sym
variable (S : Sym L)

def squareMass (x y : Msg L) := ∑ i, (x.val i*S.row i y)^2

omit [DecidableEq L] [Nontrivial L] in
theorem squareMass_cont (x : Msg L) : Continuous (S.squareMass x) :=
  continuous_finsetSum _ fun i _ => (continuous_const.mul (S.row_cont i)).pow 2

omit [Nontrivial L] in
theorem offTotal_eq (x y : Msg L) :
    S.offTotal x y = (S.link x y-1)*((S.link x y)^2-S.squareMass x y) := by
  let v i := x.val i*S.row i y
  have he (i j) : S.offTest x i j y = (S.link x y-1)*
      (v i*v j-(if i = j then v i^2 else 0)) := by
    unfold offTest v
    split
    · subst j; ring
    ring
  unfold offTotal
  simp only [he,← Finset.mul_sum,Finset.sum_sub_distrib,Fintype.sum_ite_eq,← Finset.sum_mul]
  change _ * ((∑ i, x.val i*S.row i y)*(∑ i, x.val i*S.row i y)-_) = _
  rw [← link_rows,sq]
  rfl

omit [DecidableEq L] [Nontrivial L] in
theorem squareMass_eq (x y : Msg L) :
    S.squareMass x y = S.link x y^2 * ∑ i, (S.revise x y).val i^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := S.link_pos x y
  change _ = _ * (x.val i*S.row i y/S.link x y)^2
  field_simp

omit [Nontrivial L] in
theorem update_square (x y : Msg L) :
    S.link x y * (∑ i, (S.revise x y).val i^2) ≤
    S.squareMass x y+S.offTotal x y-(S.link x y-1) := by
  rw [S.offTotal_eq,S.squareMass_eq]
  have hh := mul_le_mul_of_nonneg_left (sum_sq_one (S.revise x y))
    (mul_nonneg (S.link_pos x y).le (sq_nonneg (S.link x y-1)))
  linarith only [hh,sq_nonneg (S.link x y-1)]

theorem squareMass_mean (h : Invariant μ) (hm : Centered μ) (x : Msg L) :
    (∫ y, S.squareMass x y ∂μ.toMeasure) =
    (∑ i, x.val i^2)*(1+(qreal L-1)*S.r^2*sqSignal μ) := by
  have hi (i : L) : Integrable (fun y => (x.val i*S.row i y)^2) μ.toMeasure :=
    compact_int ((continuous_const.mul (S.row_cont i)).pow 2)
  unfold squareMass
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_pow,integral_const_mul,sq (S.row i _)]
  have hh := S.row_cross hm i i
  rw [diag_sym h] at hh
  rw [sub_eq_iff_eq_add.mp hh]
  ring

end Sym
end Astra
