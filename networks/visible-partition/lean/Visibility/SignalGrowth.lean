module
public import Visibility.LinearResponse

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open MeasureTheory

namespace SBM
variable {L : Type*} [Fintype L] (M : SBM L) (f : L → ℝ) {μ ν : Law L} {t : ℝ}

theorem response_vanish (hf : energy f μ = 0) (a : L) : M.response f μ a = 0 := by
  have he := (kills_iff (μ := μ) (linear_cont f)).mpr hf
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with u hu
  rw [he _ hu,mul_zero]
  rfl

theorem energy_difference (c : ℝ) (a : L) (μ : Law L) :
    energy (fun i => M.kernel a i - c*f i) μ =
      energy (M.kernel a) μ - 2*c*M.response f μ a + c^2 * energy f μ := by
  have h (u : Msg L) :
      (linearTest (fun i => M.kernel a i - c*f i) u)^2 =
      (M.field a u)^2 - 2*c*(M.field a u * linearTest f u) + c^2*(linearTest f u)^2 := by
    rw [linear_diff,show linearTest (fun i => c * f i) u = c * linearTest f u by
      simp only [linearTest,mul_assoc,Finset.mul_sum],field]
    ring
  have h1 : Integrable (fun u => (M.field a u)^2) μ.toMeasure := compact_int ((M.field_cont a).pow 2)
  have h2 : Integrable (fun u => 2*c*(M.field a u * linearTest f u)) μ.toMeasure :=
    (compact_int ((M.field_cont a).mul (linear_cont f))).const_mul _
  have h3 : Integrable (fun u => c^2*(linearTest f u)^2) μ.toMeasure :=
    (compact_int ((linear_cont f).pow 2)).const_mul _
  simp only [energy,h]
  erw [integral_add (h1.sub h2) h3,integral_sub h1 h2,integral_const_mul,integral_const_mul]
  rfl

theorem response_bound (hf : energy f μ = 0) (h : Astra.Refines μ ν) (a : L) :
    (M.response f ν a)^2 ≤ energy f ν * (energy (M.kernel a) ν - energy (M.kernel a) μ) := by
  rcases (energy_nonneg f ν).eq_or_lt with h0 | h0
  · rw [M.response_vanish f h0.symm a,← h0,zero_mul]
    norm_num
  let c := M.response f ν a / energy f ν
  have hu := energy_mono (fun i => M.kernel a i - c*f i) h
  rw [M.energy_difference,M.energy_difference,hf,M.response_vanish f hf] at hu
  simp only [mul_zero,sub_zero,add_zero] at hu
  unfold c at hu
  field_simp at hu
  linarith

def traceEnergy (μ : Law L) := M.prior.expect (fun a => energy (M.kernel a) μ)

theorem trace_cont : Continuous M.traceEnergy :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (energy_cont (M.kernel a))

theorem growth (ht : 0 ≤ t) {e D : ℝ} (he : M.Eigen f e) (hD : ∀ a, M.degree a ≤ D)
    (hf : energy f μ = 0) (hn : M.HasPrior ν) (h : Astra.Refines μ ν) (c : ℝ) :
    (2*c*t*e - c^2 * (t*D + t^2*(M.traceEnergy ν - M.traceEnergy μ))) * energy f ν ≤
    energy f (M.updateLaw ht hn) := by
  have hh (a) := M.response_bound f hf h a
  have h1 := M.prior.expect_mono hh
  rw [expect_mul_left,expect_sub] at h1
  have h2 : (∑ a, M.prior.weight a * (t*M.noise f ν a + t^2*(M.response f ν a)^2)) ≤
      (t*D + t^2*(M.traceEnergy ν - M.traceEnergy μ)) * energy f ν := by
    change M.prior.expect (fun a => t*M.noise f ν a + t^2*(M.response f ν a)^2) ≤ _
    rw [expect_add,expect_mul_left,expect_mul_left]
    have hb : M.prior.expect (M.noise f ν) ≤ D * energy f ν := M.noise_bound f hD ν
    unfold traceEnergy
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t),mul_le_mul_of_nonneg_left hb ht]
  apply le_trans _ (M.energy_test f ht hn c)
  rw [M.eigen_response f he]
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c)]

theorem output_positive (ht : 0 < t) {e D : ℝ} (he : M.Eigen f e) (he' : e ≠ 0)
    (hD : ∀ a, M.degree a ≤ D) (hf : energy f μ = 0)
    (hn : M.HasPrior ν) (h : Astra.Refines μ ν) (hp : 0 < energy f ν) :
    0 < energy f (M.updateLaw ht.le hn) := by
  let q := t*D + t^2*(M.traceEnergy ν - M.traceEnergy μ)
  let b := |q|+1
  have hb : 0 < b := by unfold b; positivity
  let c := t*e/b
  have hc : 0 < c^2 := sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero ht.ne' he') hb.ne')
  have H : 0 < 2*c*t*e - c^2*q := by
    have hq : 0 < 2*b - q := by unfold b; linarith [le_abs_self q, abs_nonneg q]
    have hce : c*b = t*e := div_mul_cancel₀ _ hb.ne'
    linarith [mul_pos hc hq,congrArg (c*·) hce]
  exact (mul_pos H hp).trans_le (M.growth f ht.le he hD hf hn h c)

end SBM
end Visibility
