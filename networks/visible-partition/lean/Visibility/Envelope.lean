module
public import Visibility.Belief

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real MeasureTheory

theorem pois_geom (t c : ℝ) : Summable (fun k => pois t k * c ^ k) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (t*c)).summable.mul_left (exp (-t))
  convert h using 1
  funext k
  rw [pois,mul_pow]
  ring

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) {t b : ℝ} {k : ℕ}

theorem degree_pos (a : L) : 0 < M.degree a := M.prior.expect_pos (M.positive a)

theorem field_upper (hb : ∀ a c, M.kernel a c ≤ b) (a : L) (v : Msg L) :
    M.field a v ≤ b := by
  calc
    _ ≤ ∑ c, b * v.val c := Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_right (hb a c) (v.property.1 c)
    _ = _ := by rw [← Finset.mul_sum,v.property.2,mul_one]

theorem mass_upper (hb : ∀ a c, M.kernel a c ≤ b) (ht : 0 ≤ t) (v : Children L k) :
    M.mass t v ≤ exp t * b^k := by
  calc
    _ ≤ ∑ a, M.prior.weight a * (exp t * b^k) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [star,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (M.full a).le
      have he : exp (-t*(M.degree a-1)) ≤ exp t :=
        exp_le_exp.mpr (by nlinarith [mul_nonneg ht (M.degree_pos a).le])
      have hp : (∏ i, M.field a (v i)) ≤ b^k := by
        have h := Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => (M.field_pos a (v i)).le) (fun i _ => M.field_upper hb a (v i))
        simpa using h
      exact mul_le_mul he hp (Finset.prod_nonneg fun _ _ => (M.field_pos _ _).le) (exp_pos _).le
    _ = _ := by rw [← Finset.sum_mul,M.prior.total,one_mul]

theorem lambda_upper (hb : ∀ a c, M.kernel a c ≤ b) (ht : 0 ≤ t) (v : Children L k) :
    ‖Λ (M.mass t v)‖ ≤ (exp t)^2 * (b^2)^k + 1 := by
  have hp := M.mass_pos t v
  rw [Real.norm_of_nonneg (Λ_nonneg hp)]
  rw [← pow_mul,mul_comm 2 k,pow_mul,← mul_pow]
  have h := pow_le_pow_left₀ hp.le (M.mass_upper hb ht v) 2
  unfold Λ
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le]

theorem site_bound (hb : ∀ a c, M.kernel a c ≤ b) (ht : 0 ≤ t) (μ : Law L) (k : ℕ) :
    ‖M.site t μ k‖ ≤ exp t ^ 2 * (b^2)^k + 1 := by
  unfold site
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := draws μ k)
      (f := fun v => Λ (M.mass t v)) (Eventually.of_forall (M.lambda_upper hb ht))

theorem test_bound (hb : ∀ a c, M.kernel a c ≤ b) (ht : 0 ≤ t)
    (μ : Law L) (f : C(Msg L,ℝ)) (k : ℕ) :
    ‖∫ v, M.test t f v ∂draws μ k‖ ≤ exp t * b^k * ‖f‖ := by
  have he (v : Children L k) : ‖M.test t f v‖ ≤ exp t * b^k * ‖f‖ := by
    rw [test,norm_mul,Real.norm_of_nonneg (M.mass_pos _ _).le]
    exact mul_le_mul (M.mass_upper hb ht v) (f.norm_coe_le_norm _) (norm_nonneg _)
      ((M.mass_pos _ _).le.trans (M.mass_upper hb ht v))
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := draws μ k) (Eventually.of_forall he)

theorem site_sum (ht : 0 ≤ t) (μ : Law L) :
    HasSum (fun k => pois t k * M.site t μ k) (M.psi t μ) := by
  obtain ⟨b,_,hb⟩ := M.bound
  rw [psi,pois_expect]
  apply Summable.hasSum
  apply Summable.of_norm_bounded (((pois_geom t (b^2)).mul_left (exp t ^ 2)).add
    (pois_total t).summable)
  intro k
  rw [norm_mul,Real.norm_of_nonneg (pois_nonneg ht k)]
  apply (mul_le_mul_of_nonneg_left (M.site_bound hb ht μ k) (pois_nonneg ht k)).trans_eq
  ring

end SBM
end Visibility
