module
public import Visibility.GrowthPoisson
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Real
variable {f : ℕ → ℝ} {C t u b : ℝ}

theorem Growth.has_sum (h : Growth f C) (t : ℝ) :
    HasSum (fun k => pois t k * f k) (poissonAverage f t) := by
  simpa only [pois,mul_assoc,poissonAverage,expGenerating] using
    (h.series t).hasSum.mul_left (exp (-t))

theorem Growth.bound (h : Growth f C) (ht : 0 ≤ t) : |poissonAverage f t| ≤ C*exp t := by
  have hg : HasSum (fun k => C * (pois t k * 2^k)) (C*exp t) := by
    convert (pois_total (2*t)).mul_left (C*exp t) using 1
    · funext k
      rw [pois,pois,mul_pow]
      have he : exp t * exp (-(2*t)) = exp (-t) := by rw [← exp_add];congr 1;ring
      rw [← he]
      ring
    · ring
  have he := h.has_sum t
  rw [← Real.norm_eq_abs,← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans
    ((he.summable.norm.tsum_le_tsum ?_ hg.summable).trans_eq hg.tsum_eq)
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pois_nonneg ht k)]
  exact (mul_le_mul_of_nonneg_left (h k) (pois_nonneg ht k)).trans_eq (by ring)

theorem Growth.secant (h : Growth f C) (hu : t < u) :
    ∃ v ∈ Set.Ioo t u, poissonAverage f u - poissonAverage f t =
      poissonAverage (step f) v * (u-t) := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (poissonAverage f) (poissonAverage (step f)) hu
    (fun x _ => (h.derivative x).continuousAt.continuousWithinAt)
    (fun x _ => h.derivative x)
  exact ⟨v,hv,((eq_div_iff (sub_pos.mpr hu).ne').mp he).symm⟩

theorem Growth.lip_forward (h : Growth f C) (ht : 0 ≤ t) (hu : u ≤ b) (htu : t ≤ u) :
    |poissonAverage f u-poissonAverage f t| ≤ 3*C*exp b * (u-t) := by
  rcases htu.eq_or_lt with h'|h'
  · simp [h']
  obtain ⟨v,hv,he⟩ := h.secant h'
  rw [he,abs_mul,abs_of_pos (sub_pos.mpr h')]
  exact mul_le_mul_of_nonneg_right ((h.difference.bound (ht.trans hv.1.le)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hv.2.le.trans hu)) h.difference.nonneg))
    (sub_nonneg.mpr htu)

theorem Growth.lip (h : Growth f C) (ht : t ∈ Set.Icc (0:ℝ) b) (hu : u ∈ Set.Icc (0:ℝ) b) :
    |poissonAverage f u-poissonAverage f t| ≤ 3*C*exp b * |u-t| := by
  rcases le_total t u with ht'|ht'
  · rw [abs_of_nonneg (sub_nonneg.mpr ht')]
    exact h.lip_forward ht.1 hu.2 ht'
  rw [abs_sub_comm,abs_sub_comm u t,abs_of_nonneg (sub_nonneg.mpr ht')]
  exact h.lip_forward hu.1 ht.2 ht'

theorem Growth.euler (h : Growth f C) (ht : 0 ≤ t) (hu : t+u ≤ b) (hp : 0 ≤ u) :
    |poissonAverage f (t+u) - (poissonAverage f t + u*poissonAverage (step f) t)| ≤
      9*C*exp b * u^2 := by
  rcases hp.eq_or_lt with h'|h'
  · simp [← h']
  obtain ⟨v,hv,he⟩ := h.secant (lt_add_of_pos_right t h')
  rw [add_sub_cancel_left] at he
  rw [show poissonAverage f (t+u) - (poissonAverage f t + u*poissonAverage (step f) t) =
    (poissonAverage (step f) v-poissonAverage (step f) t)*u by linarith only [he],
    abs_mul,abs_of_pos h']
  apply (mul_le_mul_of_nonneg_right
    (h.difference.lip_forward ht (hv.2.le.trans hu) hv.1.le) hp).trans
  have hc := h.nonneg
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show v-t ≤ u by linarith [hv.2])
      (by positivity : 0 ≤ 3*(3*C)*exp b)) hp).trans_eq (by ring)

end DegreeTest
end Visibility
