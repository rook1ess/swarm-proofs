module
public import Visibility.SquareForecast
public import Visibility.MeanSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

omit [DecidableEq L] in
theorem label_square (hu : ∀ a i, M.kernel a i ≤ b) (a : L) (n : ℕ) [NeZero n] :
    (M.iid n).expect (fun x => M.labelErr a x ^ 2) ≤ (2*b)^2/n := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let F := fun _ : Fin n => M.kernel a
  let P := fun _ : Fin n => M.prior
  have hb (_ : Fin n) (i) : |M.kernel a i| ≤ b := (abs_of_pos (M.positive a i)).le.trans (hu _ _)
  have hv := Listing.total_variance P F hb
  rw [covariance_centered,Listing.total_mean] at hv
  simp only [F,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← sq,P] at hv
  have he (x : Labels n L) :
      M.labelErr a x ^ 2 = ((Listing.totalValue F x-n*M.degree a)^2)/(n:ℝ)^2 := by
    rw [labelErr,sq_abs,empiricalMean,expect_uniform,Fintype.card_fin,Listing.totalValue]
    unfold F
    field_simp
  simp only [he,expect_div]
  exact (div_le_div_of_nonneg_right hv (sq_nonneg (n:ℝ))).trans_eq (by field_simp)

theorem sample_quadratic (hu : ∀ a i, M.kernel a i ≤ b) (hm : 0 < m)
    (K : Labels n L → FiniteLaw Y) (a : L) (t : ℝ) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.quadraticCost t a) ≤
    t^2*((2*b)^2/n) + (Fintype.card L:ℝ)^2*(1/m) := by
  unfold quadraticCost
  rw [sample_add,sample_mul,sample_tower _ _ _ _ hm,sample_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (M.label_square hu a n) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (expect_mono _ fun _ => pinning_bound _ _ _ _).trans_eq (expect_const _ _)

def errorBudget (t b : ℝ) (q m n : ℕ) :=
  listScale t b/n + (t^2*((2*b)^2/n)+(q:ℝ)^2*(1/m))

theorem sample_square (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (hm : 0 < m) (K : Labels n L → FiniteLaw Y) (a : L) (k : ℕ) :
    sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.squareGap t a k) ≤
      4*(M.prior.weight a*exp t)^2*(4*b^2)^k*errorBudget t b (Fintype.card L) m n := by
  apply (sample_mono _ _ _ _ _ (fun Q => M.joint_square sm hu a k Q)).trans
  rw [sample_mul,sample_add,Pin.sample_const _ _ _ _ hm]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (M.sample_quadratic hu hm K a t))
    (by positivity)

theorem quadratic_majorant (t b c R : ℝ) :
    HasSum (fun k => pois t k*c^k*(R*(4*b^2)^k))
      (exp (-t)*exp (t*c*(4*b^2))*R) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (t*c*(4*b^2))).mul_left (exp (-t))
  rw [← Real.exp_eq_exp_ℝ] at hs
  convert hs.mul_right R using 1
  funext k
  simp only [pois,mul_pow]
  ring

theorem square_weighted (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    {c : ℝ} (hc : 0 ≤ c) (hm : 0 < m) (K : Labels n L → FiniteLaw Y) (a : L) :
    let e := fun k => pois t k*c^k *
      sample (uniform (Fin n)) (labelsAt n) (M.iid n) K m (M.squareGap t a k)
    Summable e ∧ ∑' k, e k ≤ exp (-t)*exp (t*c*(4*b^2)) *
      (4*(M.prior.weight a*exp t)^2*errorBudget t b (Fintype.card L) m n) := by
  intro e
  have ht : 0 ≤ t := by
    simpa using ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.pos_of_ne_zero (NeZero.ne n)))).mp sm.pos).le
  have hp (k) : 0 ≤ pois t k*c^k := mul_nonneg (pois_nonneg ht k) (pow_nonneg hc k)
  have he (k) : 0 ≤ e k := by
    apply mul_nonneg (hp k)
    rw [← Pin.sample_const (uniform (Fin n)) (labelsAt n) (M.iid n) K hm 0]
    exact sample_mono _ _ _ _ _ fun _ => expect_nonneg _ fun _ => sq_nonneg _
  let R := 4*(M.prior.weight a*exp t)^2*errorBudget t b (Fintype.card L) m n
  have hb (k) : e k ≤ pois t k*c^k*(R*(4*b^2)^k) :=
    mul_le_mul_of_nonneg_left ((M.sample_square sm hu hm K a k).trans_eq
      (by unfold R;ring)) (hp k)
  have hs := quadratic_majorant t b c R
  have hsum := Summable.of_nonneg_of_le he hb hs.summable
  exact ⟨hsum,(hsum.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq⟩

end SBM
end Visibility
