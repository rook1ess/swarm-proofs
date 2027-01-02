module
public import Visibility.LoopBias

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Real Cycles

theorem mark_limit (b : ℝ) (s : ℕ) :
    Tendsto (markError b s) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv := (tendsto_sqrt_atTop.comp ht).const_div_atTop (2*b)
  have he : Tendsto (fun n : ℕ => (2*b*sqrt n+b)/n) atTop (𝓝 0) := by
    have hh := hv.add (ht.const_div_atTop b)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hr : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Function.comp_apply]
    field_simp
    linarith only [congrArg (fun x => b*x) (Real.sq_sqrt hr.le)]
  have hh := (ht.const_div_atTop (9*exp b*b^2)).add
    ((((ht.const_div_atTop b).const_mul (s:ℝ)).add he).const_mul (3*exp b))
  simp only [mul_zero,add_zero] at hh
  exact hh

theorem mean_limit (b : ℝ) (k : ℕ) : Tendsto (meanError b k) atTop (𝓝 0) := by
  have h := (mark_limit b k).const_mul (k:ℝ)
  rw [mul_zero] at h
  exact h

theorem pair_limit (b : ℝ) (k l : ℕ) : Tendsto (pairError b k l) atTop (𝓝 0) := by
  have hh := ((mean_limit b (k+l)).add ((tendsto_natCast_atTop_atTop.const_div_atTop b).const_mul
    (((k:ℝ)+l)^2))).add ((mean_limit b k).add (mean_limit b l))
  simp only [mul_zero,add_zero] at hh
  exact hh

theorem rest_limit (b : ℝ) (k l : ℕ) : Tendsto (rest b k l) atTop (𝓝 0) := by
  have hh := (tendsto_natCast_atTop_atTop.const_div_atTop (commonCost b k l)).add
    ((pair_limit b (k+3) (l+3)).const_mul (b^(l+3)))
  simp only [mul_zero,add_zero] at hh
  exact hh

theorem bias_limit (b : ℝ) (k : ℕ) : Tendsto (bias b k) atTop (𝓝 0) := by
  have hh := ((mean_limit b (k+3)).add
    (((fraction_lim (k+3)).sub_const 1).abs)).const_mul (b^(k+3))
  simp only [sub_self,abs_zero,mul_zero,add_zero] at hh
  exact hh

theorem covariance_limit (b : ℝ) (k l : ℕ) :
    Tendsto (covarianceError b k l) atTop (𝓝 0) := by
  have hh := ((bias_limit b k).mul_const (Cycles.diag k l)).add
    ((rest_limit b k l).const_mul (b^(k+3)))
  simp only [mul_zero,zero_mul,add_zero] at hh
  exact hh

end Weighted
end Visibility
