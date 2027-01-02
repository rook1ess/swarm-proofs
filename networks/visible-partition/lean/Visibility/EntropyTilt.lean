module
public import Visibility.RootLimit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Astra.Binary
namespace Star

theorem entropy_tilt {x y R : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) (hy : 0 < y)
    (hu : x ≤ R) (hv : y ≤ R) (hl : y⁻¹ ≤ R) :
    |Λ x - Λ y| ≤ 2 * R * |x-y| := by
  have h₁ : |log y| ≤ R := abs_le.mpr ⟨by linarith [one_sub_inv_le_log_of_pos hy],
    by linarith [log_le_sub_one_of_pos hy]⟩
  have h₂ : |log y*(x-y)| ≤ R * |x-y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have h₃ : 0 ≤ R * |x-y| := mul_nonneg (zero_le_one.trans hR) (abs_nonneg _)
  have he : Λ y + log y * (x-y) ≤ Λ x := by
    rcases hx.eq_or_lt with h|h
    · rw [← h]; unfold Λ; linarith
    exact (strict_log h hy).1
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp h₂).1]
  rcases le_total x y with h|h
  · have hc : x * log x ≤ x * log y := by
      rcases hx.eq_or_lt with he|he
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (log_le_log he h) hx
    have hd := le_mul_of_one_le_left (abs_nonneg (x-y)) hR
    unfold Λ
    linarith [(abs_le.mp h₂).2,neg_le_abs (x-y)]
  · have hx' := hy.trans_le h
    have hb : log x ≤ R := by linarith [log_le_sub_one_of_pos hx']
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₃ ⊢
    linarith [(strict_log hy hx').1,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)]

end Star

namespace SBM
open Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} (M : SBM L) {t b d : ℝ}

theorem mass_lower (ht : 0 ≤ t) (hd : 0 < d)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (v : Children L k) :
    exp (-(t*b)) * d^k ≤ M.mass t v := by
  have hf (a : L) (u : Msg L) : d ≤ M.field a u := by
    calc
      d = ∑ i, d * u.val i := by rw [← Finset.mul_sum,u.property.2,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw a i).1 (u.property.1 i)
  rw [← M.prior.expect_const (exp (-(t*b)) * d^k)]
  apply Finset.sum_le_sum
  intro a _
  have hdg : M.degree a ≤ b := (M.prior.expect_mono (f := M.kernel a) (g := fun _ => b)
    (fun i => (hw a i).2)).trans_eq (M.prior.expect_const _)
  have he : exp (-(t*b)) ≤ exp (-t*(M.degree a-1)) :=
    exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hdg ht])
  have hp : d^k ≤ ∏ j, M.field a (v j) := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hd.le) (fun j _ => hf a (v j))
  rw [star,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul he hp (by positivity) (exp_pos _).le)
    (M.prior.nonneg a)

end SBM
end Visibility
