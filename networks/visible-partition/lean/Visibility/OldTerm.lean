module
public import Visibility.MassDrift

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

variable {d : ℝ}

theorem old_point (sm : Small (t/n) b) (hd : 0 < d)
    (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b) (l : L)
    (Q : FiniteLaw (Labels n L)) (z : Fin k → Fin n) (i : Fin n) :
    exp (-(t*b))*d^k * (M.listMass t Q z * M.oldDelta t l Q (neighbors z) i ^ 2) ≤
    2*Fintype.card L * (∑ a, M.injection t a l Q z i ^ 2) +
      (M.listMass t Q z-M.mass t (kids Q z))^2 := by
  have ht : 0 ≤ t := by
    simpa using ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos).le
  have hu (a c) := (hw a c).2
  have hx := M.listed_nonneg sm hu Q z
  have hz : |M.oldDelta t l Q (neighbors z) i| ≤ 1 := by
    rw [M.old_delta]
    exact abs_expect_le _ (tagDelta_le Q l i)
  apply (mul_le_mul_of_nonneg_right (M.mass_lower ht hd hw (kids Q z))
    (mul_nonneg hx (sq_nonneg _))).trans
  apply (rescale_square hz).trans
  rw [M.total_injection sm hu, mul_assoc 2 (Fintype.card L:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (plain_sq_sum _) two_pos.le) le_rfl

theorem old_term (sm : Small (t/n) b) (hd : 0 < d) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (l : L) (k : ℕ) (Q : FiniteLaw (Labels n L)) :
    exp (-(t*b))*d^k * M.oldTerm t l k Q ≤
      2*Fintype.card L * (∑ a, M.tagSquare t a l k Q) +
      Fintype.card L * ∑ a, M.squareGap t a k Q := by
  have h := expect_mono (positions n k) fun z =>
    expect_mono (uniform (Fin n)) (M.old_point sm hd hw l Q z)
  simp only [expect_mul_left,expect_add,expect_const,expect_fintype_sum] at h
  exact h.trans (add_le_add le_rfl (M.mass_square t k Q))

def scaleSum (t : ℝ) := ∑ a, (M.prior.weight a*exp t)^2

def oldScale (t b : ℝ) (n m : ℕ) :=
  Fintype.card L * (16*b^2+4) * M.scaleSum t * errorBudget t b (Fintype.card L) m n

theorem sample_old_term (sm : Small (t/n) b) (hb : 1 ≤ b)
    (hd : 0 < d) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)
    (hm : 0 < m) (K : Labels n L → FiniteLaw Y) (l : L) (k : ℕ) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.oldTerm t l k) ≤
    d⁻¹^k * (exp (t*b)*M.oldScale t b n m * (4*b^2)^k) := by
  have hu (a c) := (hw a c).2
  have h := sample_mono (uniform (Fin n)) (labelsAt n) (M.iid n) K m
    (M.old_term sm hd hw l k)
  rw [sample_mul,sample_add,sample_mul,sample_mul,sample_sum _ _ _ _ _ hm,
    sample_sum _ _ _ _ _ hm] at h
  have he (x y : ℝ) (hi : exp (-(t*b))*d^k * x ≤ y * (4*b^2)^k) :
      x ≤ d⁻¹^k * (exp (t*b)*y * (4*b^2)^k) := by
    apply (mul_le_mul_iff_right₀ (show 0 < exp (-(t*b))*d^k by positivity)).mp
    apply hi.trans_eq
    rw [exp_neg,inv_pow]
    field_simp
  apply he
  apply h.trans
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun a _ => M.sample_tag sm hb hu hm K a l k
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun a _ => M.sample_square sm hu hm K a k
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(Fintype.card L:ℝ)))
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))).trans_eq
  simp only [← Finset.sum_mul,← Finset.mul_sum,oldScale,scaleSum]
  ring

end SBM
end Visibility
