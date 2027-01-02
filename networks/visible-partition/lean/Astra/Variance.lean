module

public import Astra.Spread

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory

variable {L : Type*} [Fintype L] {μ : Law L} {r : ℝ}

def covExp (μ : Law L) (r : ℝ) (a b : L) := Real.exp (r * second μ a b) - 1

def diagExp (μ : Law L) (r : ℝ) := ∑ a, covExp μ r a a

def avgExp (μ : Law L) (r : ℝ) := (qreal L ^ 2)⁻¹ * ∑ a, ∑ b, covExp μ r a b

theorem exp_remainder (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hx : spread μ ≤ 1) (a b : L) :
    covExp μ r a b ≤ r * second μ a b + spread μ ^ 2 := by
  have he : |r * second μ a b| ≤ spread μ := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr₁).trans (second_bound _ _ _)
  have hu := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (he.trans hx))).2
  unfold covExp
  linarith [sq_le_sq.mpr (he.trans (le_abs_self _))]

theorem diagExp_le (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hx : spread μ ≤ 1) :
    diagExp μ r ≤ r*spread μ + qreal L*spread μ^2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun a _ => exp_remainder hr hr₁ hx a a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he

theorem avgExp_le [Nonempty L] (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hx : spread μ ≤ 1) :
    avgExp μ r ≤ spread μ ^ 2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => exp_remainder hr hr₁ hx a b
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,second_total,mul_zero,zero_add,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  unfold avgExp
  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (sq_nonneg (qreal L)))).trans_eq
  change (qreal L ^ 2)⁻¹ * (qreal L * (qreal L * spread μ ^ 2)) = _
  have := qpos L
  field_simp

namespace Sym
variable (S : Sym L) [Nonempty L]

theorem centered_cross (hm : Centered μ) (t : ℝ) (a b : L) :
    Moment μ t (fun _ z => (S.branch a z-1)*(S.branch b z-1))
      (covExp μ (t*S.r^2) a b) := by
  have h := (((S.branch_cross hm t a b).sub (S.branch_moment hm t a)).sub
    (S.branch_moment hm t b)).add (Moment.const μ t 1)
  apply h.congr
  · intro k z; ring
  · unfold covExp; ring

theorem diag_moment (hm : Centered μ) (t : ℝ) :
    Moment μ t (fun _ z => ∑ a, (S.branch a z - 1)^2) (diagExp μ (t*S.r^2)) := by
  have h := Moment.total (fun a => S.centered_cross hm t a a)
  simpa only [sq,diagExp] using h

theorem norm_centered {k : ℕ} (z : Children L k) :
    ∑ a, (S.branch a z - 1) = qreal L*(S.norm z - 1) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    mul_sub,norm,mul_div_cancel₀ _ (qpos L).ne',mul_one]
  rfl

theorem avg_moment (hm : Centered μ) (t : ℝ) :
    Moment μ t (fun _ z => (S.norm z-1)^2) (avgExp μ (t*S.r^2)) := by
  have h := (Moment.total fun a => Moment.total fun b => S.centered_cross hm t a b).scale
    ((qreal L ^ 2)⁻¹)
  apply h.congr
  · intro k z
    simp only [← Fintype.sum_mul_sum, norm_centered]
    have := qpos L
    field_simp
  · rfl

theorem centered_sos {k : ℕ} (z : Children L k) :
    (∑ a, (S.branch a z - S.norm z)^2) ≤ ∑ a, (S.branch a z - 1)^2 := by
  have he (a) : (S.branch a z-S.norm z)^2 =
      (S.branch a z-1)^2 - (2*(S.norm z-1))*(S.branch a z-1)+(S.norm z-1)^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    S.norm_centered, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h := mul_nonneg (qpos L).le (sq_nonneg (S.norm z-1))
  unfold qreal at *
  linarith

theorem bias_root {k : ℕ} (z : Children L k) (a : L) :
    S.norm z * bias a (S.root z) = S.branch a z - S.norm z := by
  rw [bias, mul_sub, mul_left_comm, root_weight, mul_div_cancel₀ _ (qpos L).ne',mul_one]

variable [Nontrivial L]

theorem bias_abs (u : Msg L) (a : L) : |bias a u| ≤ qreal L := by
  have h := (Finset.single_le_sum (f := u.val) (fun i _ => u.property.1 i)
    (Finset.mem_univ a)).trans_eq u.property.2
  unfold bias
  exact abs_le.mpr ⟨by linarith [qlarge L,mul_nonneg (qpos L).le (u.property.1 a)],
    by linarith [mul_le_of_le_one_right (qpos L).le h]⟩

theorem normalized_le {ε : ℝ} (he : 0 < ε) {k : ℕ} (z : Children L k) (a : L) :
    S.norm z * bias a (S.root z)^2 ≤
      (1+ε)*(S.branch a z-S.norm z)^2 + qreal L^2/ε*(S.norm z-1)^2 := by
  let m := S.norm z
  let b := bias a (S.root z)
  let x := S.branch a z - S.norm z
  have hx : m*b = x := S.bias_root z a
  have hb : |b| ≤ qreal L := bias_abs _ _
  have h₀ : m*b^2 = x^2 + x*b*(1-m) := by rw [← hx]; ring
  have h₁ : x*b*(1-m) ≤ |x| * qreal L * |m-1| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_sub_comm 1]
    gcongr
  have h₂ : |x| * qreal L * |m-1| ≤ ε*x^2 + qreal L^2/ε*(m-1)^2 := by
    have h := sq_nonneg (ε * |x|-qreal L * |m-1|)
    have h' := mul_nonneg (sq_nonneg (qreal L)) (sq_nonneg (m-1))
    have h'' := mul_nonneg (sq_nonneg ε) (sq_nonneg x)
    field_simp
    nlinarith [show (ε * |x|-qreal L * |m-1|)^2 =
      ε^2*x^2+qreal L^2*(m-1)^2-2*ε * |x| * qreal L * |m-1| by
      rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs]; ring]
  change m*b^2 ≤ (1+ε)*x^2 + qreal L^2/ε*(m-1)^2
  linarith

end Sym
end Astra
