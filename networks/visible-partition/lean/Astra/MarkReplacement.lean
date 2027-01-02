module

public import Astra.AwayDrift

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Signal

variable {L Y Z : Type} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype Y] [Fintype Z]
    {n : ℕ} [NeZero n] (S : Sym L)
    (K H : Labels n L → FiniteLaw Y) (m : ℕ)

def Replacement := ∀ (p : FiniteLaw (Labels n L)) (f : FiniteLaw (Labels n L) → ℝ) (d : ℝ),
  0 ≤ d → SiteLip f d →
  |p.after K f - p.after H f| ≤ d*S.replaceCost^m*p.after K S.decorrelation

namespace Replacement
variable {S K H m}

theorem refl : Replacement S K K m := by
  intro p f d hd _
  have hp := zero_le_one.trans S.replaceCost_ge
  have hn : 0 ≤ p.after K S.decorrelation := after_nonneg _ _ fun _ => Real.sqrt_nonneg _
  rw [sub_self,abs_zero]
  positivity

theorem extra (h : Replacement S K H m) (J : Labels n L → FiniteLaw Z) :
    Replacement S (parallelObs K J) (parallelObs H J) m := by
  intro p f d hd hf
  simp only [after_parallel]
  rw [after_comm p K J,after_comm p H J,after_comm p K J,← after_sub,← after_mul]
  exact abs_expect_dom _ fun _ => h _ f d hd hf

theorem skip (h : Replacement S K H m) (D : Direction L Z) (i : Fin n) (hn : 2 ≤ n)
    (q : FiniteLaw (Fin n × Z)) :
    Replacement S (parallelObs K (Signal.neutral q _).send)
      (parallelObs H (D.awayMark S i hn).send) (m+1) := by
  intro p f d hd hf
  let J := (D.awayMark S i hn).send
  have he := h.extra J p f d hd hf
  simp only [after_parallel] at he
  simp only [after_parallel,after_neutral]
  apply (abs_sub_le _ (p.after K fun r => r.after J f) _).trans
  have hu : |p.after K f-p.after K (fun r => r.after J f)| ≤
      d*(2/S.r*p.after K S.decorrelation) := by
    rw [← after_sub,← after_mul,← after_mul]
    exact abs_expect_dom _ fun _ => S.away_lip _ D i hn hd hf
  have hv : p.after K (fun r => r.after J S.decorrelation) ≤
      S.amplification*p.after K S.decorrelation := by
    rw [← after_mul]
    exact p.after_mono _ fun _ => S.away_corr _ D i hn
  have hp := zero_le_one.trans S.replaceCost_ge
  have ht := one_le_pow₀ (n := m) S.replaceCost_ge
  have hw := div_nonneg (by norm_num : (0:ℝ) ≤ 2) S.hr.1.le
  have hx : 0 ≤ p.after K S.decorrelation := after_nonneg _ _ fun _ => Real.sqrt_nonneg _
  apply (add_le_add hu (he.trans (mul_le_mul_of_nonneg_left hv
    (mul_nonneg hd (pow_nonneg hp _))))).trans
  have hh := mul_le_mul_of_nonneg_right ht (mul_nonneg (mul_nonneg hd hw) hx)
  rw [pow_succ]
  conv_rhs => lhs; rhs; rhs; rw [Sym.replaceCost]
  linarith only [hh]

end Replacement
end Astra
