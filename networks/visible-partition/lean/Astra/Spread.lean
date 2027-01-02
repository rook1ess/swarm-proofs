module

public import Astra.PoissonMoment

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory Filter
variable {L : Type*} [Fintype L]

def bias (a : L) (u : Msg L) := qreal L*u.val a-1

theorem bias_cont (a : L) : Continuous (bias a) :=
  (continuous_const.mul (coord_cont _)).sub continuous_const

theorem bias_total (u : Msg L) : ∑ a, bias a u = 0 := by
  simp [bias,Finset.sum_sub_distrib,← Finset.mul_sum,u.property.2,qreal]

def second (μ : Law L) (a b : L) := ∫ u, bias a u * bias b u ∂μ.toMeasure

def spread (μ : Law L) := ∑ a, second μ a a

theorem spread_cont : Continuous (spread (L := L)) :=
  continuous_finsetSum _ fun a _ => law_cont ((bias_cont a).mul (bias_cont a))

theorem second_diag (μ : Law L) (a : L) : 0 ≤ second μ a a :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem second_total (μ : Law L) (a : L) : ∑ b, second μ a b = 0 := by
  unfold second
  rw [← integral_finsetSum _ (f := fun b u => bias a u * bias b u)
    (fun b _ => compact_int ((bias_cont a).mul (bias_cont b)))]
  simp only [← Finset.mul_sum,bias_total,mul_zero,integral_zero]

theorem spread_nonneg (μ : Law L) : 0 ≤ spread μ :=
  Finset.sum_nonneg fun a _ => second_diag μ a

theorem diag_le_spread (μ : Law L) (a : L) : second μ a a ≤ spread μ :=
  Finset.single_le_sum (f := fun i => second μ i i) (fun i _ => second_diag μ i) (Finset.mem_univ a)

theorem second_bound (μ : Law L) (a b : L) : |second μ a b| ≤ spread μ := by
  have ha (i j : L) : Integrable (fun u => bias i u * bias j u) μ.toMeasure :=
    compact_int ((bias_cont i).mul (bias_cont j))
  have he (u : Msg L) :
      |bias a u * bias b u| ≤ (bias a u*bias a u+bias b u*bias b u)/2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (bias a u-bias b u),sq_nonneg (bias a u+bias b u)]
  have h := integral_mono (ha a b).abs (((ha a a).add (ha b b)).div_const (2:ℝ)) he
  simp only [Pi.add_apply] at h
  rw [integral_div,integral_add (ha a a) (ha b b)] at h
  apply (abs_integral_le_integral_abs.trans h).trans
  change (second μ a a+second μ b b)/2 ≤ _
  linarith [diag_le_spread μ a,diag_le_spread μ b]

theorem spread_pos [Nonempty L] {μ : Law L} (h : μ ≠ trivialLaw L) : 0 < spread μ := by
  apply lt_of_le_of_ne (spread_nonneg μ)
  intro he
  have hz (a : L) : second μ a a = 0 :=
    le_antisymm ((diag_le_spread μ a).trans_eq he.symm) (second_diag μ a)
  have hb (a : L) : ∀ᵐ u ∂μ.toMeasure, bias a u = 0 := by
    have hc : Integrable (fun u => bias a u * bias a u) μ.toMeasure :=
      compact_int ((bias_cont a).mul (bias_cont a))
    have ha := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
      fun u => mul_self_nonneg (bias a u)) hc).mp (hz a)
    filter_upwards [ha] with u hu
    exact mul_self_eq_zero.mp hu
  apply h
  apply eq_trivial_of_sep
  intro a b
  unfold separation
  have ht : (fun u : Msg L => |u.val a-u.val b|) =ᵐ[μ.toMeasure] (fun _ => 0) := by
    filter_upwards [hb a,hb b] with u ha hb'
    simp only [bias] at ha hb'
    have he' := mul_left_cancel₀ (qpos L).ne' ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb').symm)
    simp [he']
  rw [integral_congr_ae ht,integral_zero]

@[simp] theorem trivial_spread [Nonempty L] : spread (trivialLaw L) = 0 := by
  unfold spread second
  apply Finset.sum_eq_zero
  intro a _
  change (∫ u, bias a u * bias a u ∂Measure.dirac (origin L)) = 0
  simp [bias,origin,(qpos L).ne']

theorem spread_integral (μ : Law L) :
    spread μ = ∫ u, ∑ a, bias a u ^ 2 ∂μ.toMeasure := by
  rw [integral_finsetSum _ (f := fun a u => bias a u ^ 2)
    (fun a _ => compact_int ((bias_cont a).pow 2))]
  simp only [spread,second,sq]

namespace Sym
variable (S : Sym L) [Nonempty L] {μ : Law L}

theorem row_cross (hm : Centered μ) (a b : L) :
    (∫ v, S.row a v*S.row b v ∂μ.toMeasure) - 1 = S.r^2 * second μ a b := by
  have h (v : Msg L) : S.row a v * S.row b v =
      (S.row a v + S.row b v - 1) + S.r^2 * (bias a v*bias b v) := by
    unfold row bias; ring
  have hi (j) := compact_int (μ := μ.toMeasure) (S.row_cont j)
  have hj : Integrable (fun v => S.row a v + S.row b v - 1) μ.toMeasure :=
    ((hi a).add (hi b)).sub (integrable_const _)
  have hk : Integrable (fun v => S.row a v + S.row b v) μ.toMeasure := (hi a).add (hi b)
  simp only [h]
  rw [integral_add hj ((compact_int (f := fun v => bias a v * bias b v) ((bias_cont a).mul (bias_cont b))).const_mul _),
    integral_sub hk (integrable_const _),integral_add (hi a) (hi b),integral_const_mul,
    S.row_mean hm,S.row_mean hm]
  simp [second]

theorem branch_cross (hm : Centered μ) (t : ℝ) (a b : L) :
    Moment μ t (fun _ z => S.branch a z*S.branch b z)
      (Real.exp ((t*S.r^2)*second μ a b)) := by
  have h := Moment.product μ t (w := fun v => S.row a v * S.row b v) ((S.row_cont a).mul (S.row_cont b))
  apply h.congr
  · intro k v
    simp only [branch,Finset.prod_mul_distrib]
  · rw [S.row_cross hm, mul_assoc]

end Sym
end Astra
