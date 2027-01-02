module
public import Visibility.ResidualRate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

variable {s : ℝ}

def seriesPower (t b : ℝ) (k : ℕ) : ℝ := (t*b)^k/k.factorial

def densityCharge (s t b : ℝ) (k : ℕ) :=
  (seriesPower t b k-seriesPower s b k) + seriesPower s b k * (b*(t-s))

theorem charge_sum (_hs : 0 ≤ s) (hst : s ≤ t) (hb : 0 ≤ b) :
    HasSum (densityCharge s t b)
      (exp (t*b)-exp (s*b)+exp (s*b)*(b*(t-s))) ∧
    exp (t*b)-exp (s*b)+exp (s*b)*(b*(t-s)) ≤ 2*b*exp (t*b)*(t-s) := by
  have he (r : ℝ) : HasSum (seriesPower r b) (exp (r*b)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := mul_le_mul_of_nonneg_right hst hb
  refine ⟨((he t).sub (he s)).add ((he s).mul_right _),?_⟩
  have hi := exp_lip_below (le_refl (t*b)) h
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
    abs_of_nonneg (sub_nonneg.mpr h)] at hi
  have h' := mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (mul_nonneg hb (sub_nonneg.mpr hst))
  linarith only [hi,h']

theorem series_nonneg (hs : 0 ≤ s) (hst : s ≤ t) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ densityCharge s t b k := by
  have h := pow_le_pow_left₀ (mul_nonneg hs hb) (mul_le_mul_of_nonneg_right hst hb) k
  exact add_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right h (by positivity)))
    (mul_nonneg (by unfold seriesPower;positivity) (mul_nonneg hb (sub_nonneg.mpr hst)))

omit [DecidableEq L] in
theorem poisson_star (t : ℝ) (a : L) (v : Children L k) :
    pois t k * M.star t a v =
    M.prior.weight a * ((t^k * exp (-t*M.degree a)/k.factorial) * ∏ i, M.field a (v i)) := by
  have h : exp (-t*M.degree a) = exp (-t)*exp (-t*(M.degree a-1)) := by
    rw [← exp_add];congr 1;ring
  rw [h,pois,star];ring

omit [DecidableEq L] in
theorem poisson_move (hs : 0 ≤ s) (hst : s ≤ t) (_hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (v : Children L k) :
    |pois t k * M.star t a v - pois s k * M.star s a v| ≤
    M.prior.weight a * densityCharge s t b k := by
  have h₁ := M.degree_pos a
  have h₂ : M.degree a ≤ b :=
    (M.prior.expect_mono (f := M.kernel a) (g := fun _ => b) (fun i => hu a i)).trans_eq
      (M.prior.expect_const _)
  have h₃ : -t*M.degree a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs.trans hst)) h₁.le
  have h₄ : -s*M.degree a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) h₁.le
  have h₅ : |exp (-t*M.degree a)-exp (-s*M.degree a)| ≤ b*(t-s) := by
    apply (exp_lip_below h₃ h₄).trans
    rw [exp_zero,one_mul,← sub_mul,neg_sub_neg,abs_mul,abs_of_pos h₁,
      abs_of_nonpos (sub_nonpos.mpr hst),neg_sub,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hst)
  have he : |t^k*exp (-t*M.degree a)-s^k*exp (-s*M.degree a)| ≤
      (t^k-s^k) + s^k*(b*(t-s)) := by
    apply (abs_sub_le _ (s^k*exp (-t*M.degree a)) _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (exp_pos _),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs hst k)),abs_of_nonneg (pow_nonneg hs _)]
    exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_pow_left₀ hs hst k))
      (exp_le_one_iff.mpr h₃)) (mul_le_mul_of_nonneg_left h₅ (pow_nonneg hs _))
  have hp : |∏ j, M.field a (v j)| ≤ b^k := by
    rw [abs_of_pos (Finset.prod_pos fun _ _ => M.field_pos _ _)]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => (M.field_pos a (v j)).le) fun j _ => M.field_upper hu a (v j)
  rw [poisson_star,poisson_star,← mul_sub,abs_mul,abs_of_pos (M.full _),← sub_mul,
    abs_mul,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (k.factorial:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (M.full _).le
  apply (mul_le_mul (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (k.factorial:ℝ))) hp
    (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans he) (by positivity))).trans_eq
  simp only [densityCharge,seriesPower,mul_pow]; ring

end SBM
end Visibility
