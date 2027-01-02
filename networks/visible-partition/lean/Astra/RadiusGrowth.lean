module

public import Astra.RadiusUpdate
public import Astra.HighSamples

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw Equiv

variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] {μ : Law L}

theorem exp_gap {z a : ℝ} (hz : 0 < z) (ha : a ≤ 1)
    (h : z+1 ≤ Real.exp (a*z)) : 1-a ≤ z := by
  have he : (z+1)*(1-a*z) ≤ 1 := by
    have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a*z)))
      (show 0 ≤ z+1 by positivity)
    have hi := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(a*z))).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hi
    linarith only [hu,hi]
  apply le_of_mul_le_mul_right _ hz
  linarith only [he,mul_le_mul_of_nonneg_right ha (sq_nonneg z)]

namespace Sym
variable (S : Sym L) {t : ℝ}

def stepFactor (μ : Law L) := 1+7*qreal L*S.fieldSignal μ

theorem response_bound (hq : 5 ≤ qreal L) (h : Invariant μ) (hm : Centered μ) (k : ℕ) :
    7*qreal L*S.response μ (radFn L) k+(qreal L-1) ≤ (qreal L-1)*S.stepFactor μ^k := by
  have hh := qpos L
  have hp := S.fieldSignal_nonneg μ
  induction k with
  | zero =>
    rw [response_zero]
    have h₀ : radFn L (origin L) = 0 := by
      change radius (origin L) = 0
      simp [radius,bias,origin,mul_inv_cancel₀ hh.ne']
    rw [h₀,pow_zero]; simp
  | succ k ih =>
    have hi := mul_le_mul_of_nonneg_left
      (S.response_upper hm (S.update_radius hq h hm) k) (show 0 ≤ 7*qreal L by positivity)
    have hv : 0 < S.stepFactor μ := by unfold stepFactor; positivity
    have hu := mul_le_mul_of_nonneg_right ih hv.le
    rw [pow_succ]
    change _ ≤ (qreal L-1)*(S.stepFactor μ^k*S.stepFactor μ)
    have he : 1+7*qreal L*S.fieldSignal μ = S.stepFactor μ := rfl
    rw [he] at hi
    linarith only [hi,hu,congrArg (fun r => (qreal L-1)*r) he]

theorem fixed_exponential (hq : 5 ≤ qreal L) (h : Invariant μ) (ht : 0 ≤ t) (hf : S.Fixed t μ) :
    7*qreal L*sqSignal μ + 1 ≤ Real.exp (t*S.r^2*(7*qreal L*sqSignal μ)) := by
  have hs := (S.posterior_moment ht hf.1 radius_cont).sum
  rw [hf.2,signal_integral] at hs
  have h₁ : HasSum (fun k => pois t k*(7*qreal L*S.response μ (radFn L) k+(qreal L-1)))
      (7*qreal L*((qreal L-1)*sqSignal μ)+(qreal L-1)) := by
    have he := (hs.mul_left (7*qreal L)).add ((pois_total t).mul_right (qreal L-1))
    rw [one_mul] at he
    simp only [mul_add,mul_left_comm (pois t _) (7*qreal L)]
    exact he
  have h₂ : HasSum (fun k => pois t k*((qreal L-1)*S.stepFactor μ^k))
      ((qreal L-1)*Real.exp (t*S.r^2*(7*qreal L*sqSignal μ))) := by
    have hi := (pois_power t (S.stepFactor μ)).mul_left (qreal L-1)
    rw [show t*S.stepFactor μ-t=t*S.r^2*(7*qreal L*sqSignal μ) by unfold stepFactor fieldSignal; ring] at hi
    simp only [mul_left_comm (pois t _) (qreal L-1)]
    exact hi
  have hu := h₁.summable.tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_left (S.response_bound hq h hf.1 k) (pois_nonneg ht k)) h₂.summable
  rw [h₁.tsum_eq,h₂.tsum_eq] at hu
  apply le_of_mul_le_mul_left _ (qlarge L)
  linarith only [hu]

theorem fixed_signal_bound (hq : 5 ≤ qreal L) (h : Invariant μ) (ht : 0 ≤ t)
    (hf : S.Fixed t μ) (hne : μ ≠ trivialLaw L) (hs : t*S.r^2 ≤ 1) :
    1-t*S.r^2 ≤ 7*qreal L*sqSignal μ := by
  have hp := div_pos (spread_pos hne) (mul_pos (qpos L) (qlarge L))
  have := qpos L
  apply exp_gap _ hs (S.fixed_exponential hq h ht hf)
  unfold sqSignal
  positivity

end Sym
end Astra
