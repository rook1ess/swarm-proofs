module

public import Astra.PinMean

@[expose] public section
noncomputable section
namespace Astra.FiniteLaw

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : FiniteLaw X) (K : X → FiniteLaw Y) (R : X → FiniteLaw Z)

theorem ext_weight {p q : FiniteLaw X} (he : ∀ x, p.weight x = q.weight x) : p = q := by
  cases p; cases q; simp_all only [mk.injEq]; exact funext he

theorem bayes_twice (x : X) (y : Y) (z : Z) :
    ((p.output K).weight y * ((p.posterior K y).output R).weight z) *
      ((p.posterior K y).posterior R z).weight x =
      p.weight x * (K x).weight y * (R x).weight z := by
  rw [mul_assoc,bayes,← mul_assoc,bayes]

theorem after_comm (F : FiniteLaw X → ℝ) :
    p.after K (fun r => r.after R F) = p.after R (fun r => r.after K F) := by
  unfold after expect
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  have he (x : X) := ((p.bayes_twice K R x y z).trans (mul_right_comm _ _ _)).trans
    (p.bayes_twice R K x z y).symm
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => he x)
  rw [← Finset.mul_sum,← Finset.mul_sum,total,total,mul_one,mul_one] at h
  rw [h]
  by_cases hh : (p.output R).weight z * ((p.posterior R z).output K).weight y = 0
  · rw [hh,zero_mul,zero_mul]
  congr 2
  exact ext_weight fun x => mul_left_cancel₀ hh (by simpa only [h] using he x)

end Astra.FiniteLaw

namespace Astra
open FiniteLaw Binary

variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n]
    (p : FiniteLaw (Labels n L)) {Y : Type*} [Fintype Y]
    (K : Labels n L → FiniteLaw Y)

theorem pin_after (F : FiniteLaw (Labels n L) → ℝ) :
    pin p (fun r => r.after K F) = p.after K (fun r => pin r F) := by
  unfold pin
  simp only [after_comm p _ K F]
  exact swap_expect _ _ _

theorem pins_after (k : ℕ) (F : FiniteLaw (Labels n L) → ℝ) :
    pins k (fun r => r.after K F) p = p.after K (pins k F) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [pins_step]
    have he : pins k (fun r => r.after K F) = fun r => r.after K (pins k F) := funext ih
    rw [he,pin_after]
    exact congrArg (p.after K) (funext (fun r => (pins_step r k F).symm))

namespace Model
variable (M : Model L) {t l h : ℝ}

/-- Finite quantitative error after random pinning, with no independence
    assumption on the joint law of labels. -/
theorem smooth_slope (s : Small (t/n) h) (hl : 0 < l) (hb : M.Limits l h)
    (k : ℕ) [NeZero k] :
    (smoothPins k (fun r => M.graphSlope r t) p -
      smoothPins k (fun r => M.observe r t M.productEnergy) p)^2 ≤
        ((2/l + 2*h)^2 / 2) * (qreal L*h^2) / k + 2*((t*fee l h + 2*h^2)/n)^2 := by
  let F := fun r : FiniteLaw (Labels n L) => r.after (M.channel t) M.monitor
  have hc (r) : F r ∈ Set.Icc 0 (qreal L*h^2) :=
    r.after_interval _ (fun r => M.monitor_cap r hb)
  apply smooth_error p k (by positivity) hc
  intro r
  unfold F
  rw [pin_after]
  exact M.slope_pinned r s hl hb

end Model
end Astra
