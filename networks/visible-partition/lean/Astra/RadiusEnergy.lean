module

public import Astra.RadiusGrowth

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

namespace Sym
variable (S : Sym L)

theorem link_row_mean (h : Invariant μ) (hm : Centered μ) (x : Msg L) (a : L) :
    (∫ y, S.row a y*S.link x y ∂μ.toMeasure) = 1+S.fieldSignal μ*bias a x := by
  have he (y : Msg L) : S.row a y*S.link x y = ∑ b, x.val b*(S.row a y*S.row b y) := by
    rw [S.link_rows,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (b) : Integrable (fun y => x.val b*(S.row a y*S.row b y)) μ.toMeasure :=
    compact_int (continuous_const.mul ((S.row_cont _).mul (S.row_cont _)))
  have hv (b) : (∫ y, S.row a y*S.row b y ∂μ.toMeasure) = 1 + S.fieldSignal μ*C a b := by
    rw [sub_eq_iff_eq_add.mp (S.row_cross hm a b),second_sym h,fieldSignal]; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul,hv,mul_add,mul_one,mul_left_comm (x.val _) (S.fieldSignal μ),
    Finset.sum_add_distrib,← Finset.mul_sum,x.property.2,average_C]

theorem link_sq_mean (h : Invariant μ) (hm : Centered μ) (x : Msg L) :
    (∫ y, (S.link x y-1)^2 ∂μ.toMeasure) = S.fieldSignal μ*radius x := by
  have he (y : Msg L) : (S.link x y-1)^2 =
      (∑ a, x.val a * (S.row a y*S.link x y))-2*S.link x y+1 := by
    simp only [← mul_assoc,← Finset.sum_mul,← S.link_rows]
    ring
  have hi (a) : Integrable (fun y => x.val a*(S.row a y*S.link x y)) μ.toMeasure :=
    compact_int (continuous_const.mul ((S.row_cont _).mul (S.link_cont_right x)))
  have hh : Integrable (fun y => ∑ a, x.val a*(S.row a y*S.link x y)) μ.toMeasure :=
    integrable_finsetSum _ fun i _ => hi i
  have hg : Integrable (fun y => 2*S.link x y) μ.toMeasure :=
    (compact_int (S.link_cont_right x)).const_mul _
  simp_rw [he]
  have hu : Integrable (fun y => (∑ a, x.val a*(S.row a y*S.link x y))-2*S.link x y)
      μ.toMeasure := hh.sub hg
  rw [integral_add hu (integrable_const (1:ℝ)),integral_sub hh hg,
    integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul]
  simp only [integral_const_mul,S.link_row_mean h hm x,S.link_mean hm,mul_add,mul_one,
    mul_left_comm (x.val _) (S.fieldSignal μ),Finset.sum_add_distrib,← Finset.mul_sum,
    x.property.2,bias_sum]
  ring

theorem probe_energy_lower (h : Invariant μ) (hm : Centered μ) (x : Msg L) :
    S.fieldSignal μ*radius x ≤ (2*qreal L+2)*S.probe μ x := by
  rw [← S.link_sq_mean h hm x,probe,← integral_const_mul]
  apply integral_mono (compact_int (f := fun y => (S.link x y-1)^2)
    (((S.link_cont_right x).sub continuous_const).pow 2))
    ((compact_int (S.log_link_cont x)).const_mul _)
  intro y
  have hu : S.link x y ≤ 2*(qreal L/2) := by
    apply (S.link_upper x y).trans
    unfold upper
    have := mul_le_of_le_one_right (qlarge L).le S.hr.2.le
    linarith
  exact (Λ_lower (S.link_pos x y) hu).trans_eq (by ring)

theorem signal_energy (hq : 5 ≤ qreal L) (h : Invariant μ) (hm : Centered μ) :
    S.r^2*sqSignal μ^2 ≤ 6*S.Hamiltonian μ := by
  have hu := integral_mono (μ := μ.toMeasure)
    (show Integrable (fun x => S.fieldSignal μ * radius x) μ.toMeasure from
      (compact_int radius_cont).const_mul _)
    (show Integrable (fun x => (2*qreal L+2)*S.probe μ x) μ.toMeasure from
      (compact_int (S.probe_cont μ)).const_mul _)
    (S.probe_energy_lower h hm)
  rw [integral_const_mul,integral_const_mul,signal_integral,fieldSignal] at hu
  change _ ≤ _*S.coupling μ μ at hu
  have he := mul_le_mul_of_nonneg_right (show 2*qreal L+2 ≤ 3*(qreal L-1) by linarith)
    (S.coupling_nonneg μ μ)
  apply le_of_mul_le_mul_left _ (qlarge L)
  unfold Hamiltonian
  linarith only [hu,he]

end Sym
end Astra
