module

public import Astra.Triple

@[expose] public section
noncomputable section
namespace Astra
open MeasureTheory FiniteLaw
variable {L : Type*} [Fintype L] [Nontrivial L]

def radius (u : Msg L) := (uniform L).expect fun a => bias a u ^ 2

theorem radius_cont : Continuous (radius (L := L)) := by
  unfold radius expect
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((bias_cont i).pow 2)

theorem signal_integral (μ : Law L) : ∫ u, radius u ∂μ.toMeasure = (qreal L-1)*sqSignal μ := by
  simp only [radius,expect_uniform,integral_div, ← spread_integral,spread_scale]
  change qreal L * (qreal L-1) * sqSignal μ / qreal L = _
  have := qpos L
  field_simp

theorem seed_signal [DecidableEq L] {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (μ : Law L) :
    sqSignal (seed hz μ) = (1-z)*sqSignal μ + z*sqSignal (reveal L) := by
  apply mul_left_cancel₀ (qlarge L).ne'
  rw [← signal_integral,seed_int hz _ radius_cont,signal_integral,signal_integral]
  ring

theorem C_average [DecidableEq L] (a : L) : (uniform L).expect (C a) = 0 := by
  rw [expect_uniform,sum_C, zero_div]

theorem C_second [DecidableEq L] (a : L) :
    (uniform L).expect (fun i => C a i ^ 2) = qreal L-1 := by
  simp only [expect_uniform,sq,sum_CC,C_same]
  exact mul_div_cancel_left₀ _ (qpos L).ne'

theorem vertex_signal [DecidableEq L] : sqSignal (reveal L) = 1 := by
  have hr (i : L) : radius (vertex i) = qreal L-1 := by
    have he (j : L) : bias j (vertex i) = C i j := by simp [bias,C,vertex,mul_ite]
    simp only [radius,he,C_second]
  apply mul_left_cancel₀ (qlarge L).ne'
  rw [← signal_integral,reveal_int]
  simp only [hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_one]
  exact mul_div_cancel_left₀ _ (qpos L).ne'

namespace Sym
variable (S : Sym L) {μ : Law L} {t : ℝ}

theorem radius_id {k : ℕ} (v : Children L k) :
    S.norm v ^ 2 * radius (S.root v) = S.meanSquare v - S.norm v * S.norm v := by
  have he (a) : S.norm v ^ 2 * bias a (S.root v) ^ 2 =
      S.branch a v * S.branch a v - 2*S.norm v * S.branch a v + S.norm v ^ 2 := by
    rw [← mul_pow,bias_root]; ring
  unfold radius
  rw [← expect_mul_left]
  simp only [he,expect_add,expect_sub,expect_mul_left,mean_eq,expect_const,meanSquare]
  ring

theorem second_lower_point {k : ℕ} (v : Children L k) :
    2*S.meanSquare v - 2*(S.norm v*S.norm v) - S.meanSquare v*S.norm v +
      S.norm v*S.norm v*S.norm v ≤ S.norm v * radius (S.root v) := by
  have hh : 0 ≤ radius (S.root v) := expect_nonneg _ fun _ => sq_nonneg _
  have he := S.radius_id v
  have hp := mul_nonneg (mul_nonneg (S.norm_pos v).le hh) (sq_nonneg (S.norm v-1))
  linarith [congrArg (fun x => x*S.norm v) he]

theorem second_lower (ht : 0 ≤ t) (hm : Centered μ) :
    2*S.avg2 μ t - 2*S.mix2 μ t - S.avg3 μ t + S.mix3 μ t ≤
      (qreal L-1)*sqSignal (S.bpLaw ht hm) := by
  have he := ((((S.avg2_moment hm t).scale 2).sub
    ((S.mix2_moment hm t).scale 2)).sub (S.avg3_moment hm t)).add (S.mix3_moment hm t)
  rw [← signal_integral]
  exact he.mono (S.posterior_moment ht hm radius_cont) ht fun _ z => S.second_lower_point z

end Sym
end Astra
