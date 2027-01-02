module

public import Astra.Fourth

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

theorem Moment.abs_le {L : Type*} [Fintype L] {μ : Law L} {t a b : ℝ} {f g : Observable L}
    (hf : Moment μ t f a) (hg : Moment μ t g b) (ht : 0 ≤ t) (h : ∀ k z, |f k z| ≤ g k z) :
    |a| ≤ b := by
  apply _root_.abs_le.mpr
  constructor
  · have hh := (hf.scale (-1)).mono hg ht (fun k z => by linarith [(_root_.abs_le.mp (h k z)).1])
    linarith
  · exact hf.mono hg ht (fun k z => (_root_.abs_le.mp (h k z)).2)

namespace Sym
variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
  {μ : Law L} {t η : ℝ}

omit [DecidableEq L] in
theorem quartic_moment (hm : Centered μ) (t : ℝ) (a : L) :
    Moment μ t (fun _ z => quartic (S.branch a z))
      (Real.exp (S.fourthExponent μ t a)-1) := by
  have hc : Continuous (fun u => S.row a u ^ 4) := (S.row_cont a).pow 4
  have hh := ((Moment.product μ t hc).sub ((S.branch_moment hm t a).scale 4)).add
    (Moment.const μ t 3)
  apply hh.congr
  · intro k z
    simp only [quartic,branch,Finset.prod_pow]
  · unfold fourthExponent; ring

def rawThird (μ : Law L) (t : ℝ) (a : L) :=
  Real.exp (S.three μ t a a a)-3*Real.exp (S.two μ t a a)+2

omit [DecidableEq L] in
theorem raw_moment (hm : Centered μ) (t : ℝ) (a : L) :
    Moment μ t (fun _ z => (S.branch a z-1)^3) (S.rawThird μ t a) := by
  have hh := (((S.triple_moment hm t a a a).sub ((S.branch_cross hm t a a).scale 3)).add
    ((S.branch_moment hm t a).scale 3)).sub (Moment.const μ t 1)
  apply hh.congr
  · intro k z; ring
  · unfold rawThird two; ring

omit [DecidableEq L] in
theorem posterior_cube (hm : Centered μ) (ht : 0 ≤ t) (a : L) :
    Moment μ t (fun _ z => S.norm z * bias a (S.root z)^3)
      (third (S.bpLaw ht hm) a a a) := by
  have he := S.posterior_moment ht hm (f := fun u => bias a u * bias a u * bias a u)
    (((bias_cont a).mul (bias_cont a)).mul (bias_cont a))
  apply he.congr _ rfl
  intro k z; ring

omit [DecidableEq L] in
theorem bias_add_abs (u : Msg L) (a : L) : |1 + bias a u| ≤ qreal L := by
  have hh := (Finset.single_le_sum (f := u.val) (fun i _ => u.property.1 i)
    (Finset.mem_univ a)).trans_eq u.property.2
  rw [bias,add_sub_cancel,abs_of_nonneg (mul_nonneg (qpos L).le (u.property.1 a))]
  exact mul_le_of_le_one_right (qpos L).le hh

omit [DecidableEq L] in
theorem cube_compare (hm : Centered μ) (ht : 0 ≤ t) (hη : 0 < η) (a : L) :
    |third (S.bpLaw ht hm) a a a - S.rawThird μ t a| ≤
      qreal L^2*(1+3/η)*avgExp μ (t*S.r^2) +
      3*qreal L^2*η*(Real.exp (S.fourthExponent μ t a)-1) := by
  apply ((S.posterior_cube hm ht a).sub (S.raw_moment hm t a)).abs_le
    (((S.avg_moment hm t).scale (qreal L^2*(1+3/η))).add
      ((S.quartic_moment hm t a).scale (3*qreal L^2*η))) ht
  intro k z
  exact cube_error (S.branch_pos a z).le (bias_abs _ _) (bias_add_abs _ _)
    (by linarith [qlarge L]) hη (S.bias_root z a)

theorem raw_error (h : Invariant μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1)
    (hx : envelope L * sqSignal μ ≤ 1) (a : L) :
    |S.rawThird μ t a - t*S.r^3*third μ a a a| ≤ 4*(envelope L*sqSignal μ)^2 := by
  have hl (x : ℝ) (he : |x| ≤ envelope L*sqSignal μ) :
      |Real.exp x - 1 - x| ≤ (envelope L*sqSignal μ)^2 :=
    (Real.abs_exp_sub_one_sub_id_le (he.trans hx)).trans (sq_le_sq.mpr (he.trans (le_abs_self _)))
  have h1 := abs_le.mp (hl _ (S.two_small h ht hr a a))
  have h2 := abs_le.mp (hl _ (S.triple_bound h ht hr a a a))
  unfold rawThird three at *
  rw [abs_le]
  constructor <;> linarith

def skewConst (L : Type*) [Fintype L] (η : ℝ) :=
  (qreal L^2*(1+3/η)) * (qreal L*(qreal L-1))^2 + 4*(envelope L)^2

theorem skew_error (h : Invariant μ) (hm : Centered μ) (ht : 0 ≤ t) (hr : t*S.r^2 ≤ 1)
    (hη : 0 < η) (hx : envelope L * sqSignal μ ≤ 1)
    (hx' : S.fourthCap * sqSignal μ ≤ 1) (hx'' : spread μ ≤ 1) (a : L) :
    |third (S.bpLaw ht hm) a a a - t*S.r^3*third μ a a a| ≤
      skewConst L η * sqSignal μ ^ 2 +
      (6*qreal L^2*S.fourthCap)*η*sqSignal μ := by
  have he := S.fourth_bound h hm ht hr a
  have hq := qpos L
  have h1 : Real.exp (S.fourthExponent μ t a)-1 ≤ 2*(S.fourthCap*sqSignal μ) := by
    have hl : |S.fourthExponent μ t a| ≤ S.fourthCap*sqSignal μ := by
      rw [abs_of_nonneg he.1]
      exact he.2
    have hu := (le_abs_self _).trans (Real.abs_exp_sub_one_le (hl.trans hx'))
    linarith
  have h2 := avgExp_le (mul_nonneg ht (sq_nonneg S.r)) hr hx''
  rw [spread_scale] at h2
  have hg := S.cube_compare hm ht hη a
  apply (abs_sub_le _ (S.rawThird μ t a) _).trans
  apply (add_le_add hg (S.raw_error h ht hr hx a)).trans
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ qreal L^2*(1+3/η)))
    (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3*qreal L^2*η))
  apply (add_le_add hh le_rfl).trans_eq
  unfold skewConst
  ring

end Sym
end Astra
