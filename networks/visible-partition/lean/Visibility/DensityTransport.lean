module
public import Visibility.DensityStar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

open MeasureTheory
variable {s C : ℝ}

omit [DecidableEq L] in
theorem poisson_test (hs : 0 ≤ s) (hst : s ≤ t) (hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (v : Children L k) :
    |pois t k*M.test t f v - pois s k*M.test s f v| ≤ (‖f‖+2*C)*densityCharge s t b k := by
  have he := test_gap f hc (ε := 0) (fun x y => by simpa using hl x y)
    (pois t k * M.mass t v) _ (mul_nonneg (pois_nonneg hs k) (M.mass_pos s v).le)
    (M.root t v) (M.root s v)
  simp only [zero_mul,add_zero,jointGap,mul_assoc,root_weight] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.sum_le_sum fun a _ => M.poisson_move hs hst hb hu a v).trans_eq
  rw [← Finset.sum_mul,M.prior.total,one_mul]

omit [DecidableEq L] in
theorem density_move (hs : 0 ≤ s) (hst : s ≤ t) (hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (μ : Law L) :
    |M.bpValue t μ f-M.bpValue s μ f| ≤ (‖f‖+2*C)*(2*b*exp (t*b)*(t-s)) := by
  have he := (M.bpValue_sum (hs.trans hst) μ f).sub (M.bpValue_sum hs μ f)
  have hl' (j : ℕ) :
      |pois t j*(∫ v, M.test t f v ∂draws μ j) - pois s j*(∫ v, M.test s f v ∂draws μ j)| ≤
        (‖f‖+2*C)*densityCharge s t b j := by
    have hi (r : ℝ) : Integrable (fun v => pois r j*M.test r f v) (draws μ j) :=
      compact_int (continuous_const.mul (M.test_cont r f.continuous))
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (hi t) (hi s),← Real.norm_eq_abs]
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := draws μ j)
        (f := fun v => pois t j*M.test t f v-pois s j*M.test s f v)
        (Eventually.of_forall (fun v => M.poisson_test hs hst hb hu f hc hl v))
  obtain ⟨ha,hb'⟩ := charge_sum hs hst hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ ‖f‖+2*C))
  apply le_of_tendsto_of_tendsto he.abs (ha.mul_left _)
  apply Eventually.of_forall
  intro a
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hl' j)

end SBM
end Visibility
