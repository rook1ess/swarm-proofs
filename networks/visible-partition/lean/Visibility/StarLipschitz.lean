module
public import Visibility.ShiftCoupling
public import Visibility.ProductDiff

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

omit [DecidableEq L] in
theorem field_move (hu : ∀ a i, M.kernel a i ≤ b) (a : L) (u v : Msg L) :
    |M.field a u - M.field a v| ≤ b*distance₁ u v := by
  rw [field,field,linearTest,linearTest,← Finset.sum_sub_distrib,distance₁,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_of_pos (M.positive a i)]
  exact mul_le_mul_of_nonneg_right (hu a i) (abs_nonneg _)

omit [DecidableEq L] in
theorem field_product (hb : 0 < b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (u v : Children L k) :
    |(∏ j, M.field a (u j)) - (∏ j, M.field a (v j))| ≤
    b^k * ∑ j, distance₁ (u j) (v j) := by
  have h (w : Children L k) (i : Fin k) : M.field a (w i)/b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (M.field_pos _ _).le hb.le,
      (div_le_one hb).mpr (M.field_upper hu _ _)⟩
  have he := Weighted.product_diff (h u) (h v) Finset.univ
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,← sub_div,abs_div,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,abs_of_pos (pow_pos hb k)] at he
  rw [mul_comm (b^k),← div_le_iff₀ (pow_pos hb k)]
  apply he.trans
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_div,abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm]
  exact M.field_move hu _ _ _

omit [DecidableEq L] in
theorem star_product_move (ht : 0 ≤ t) (hb : 0 < b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (u v : Children L k) :
    |M.star t a u-M.star t a v| ≤
      M.prior.weight a*(exp t*b^k * ∑ j, distance₁ (u j) (v j)) := by
  rw [star,star,← mul_sub,abs_mul,abs_of_pos (mul_pos (M.full a) (exp_pos _)),mul_assoc]
  have h := exp_le_exp.mpr (show -t*(M.degree a-1) ≤ t by
    linarith [mul_nonneg ht (M.degree_pos a).le])
  apply mul_le_mul_of_nonneg_left _ (M.prior.nonneg _)
  rw [mul_assoc (exp t)]
  exact mul_le_mul h (M.field_product hb hu a u v) (abs_nonneg _) (exp_pos _).le

omit [DecidableEq L] in
theorem child_move (ht : 0 ≤ t) (hb : 0 < b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (u v : Children L k) :
    |M.test t f u-M.test t f v| ≤
      ((‖f‖+2*C)*(exp t*b^k)) * ∑ j, distance₁ (u j) (v j) := by
  have h := test_gap f hc (ε := 0) (fun x y => by simpa using hl x y)
    (M.mass t u) _ (M.mass_pos t v).le (M.root t u) (M.root t v)
  rw [zero_mul,add_zero] at h
  apply h.trans
  simp only [jointGap,M.root_weight]
  rw [mul_assoc (‖f‖+2*C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.sum_le_sum fun a _ => M.star_product_move ht hb hu a u v).trans_eq
  rw [← Finset.sum_mul,M.prior.total,one_mul]

end SBM
end Visibility
