module
public import Visibility.Envelope

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace DegreeTest
open Real

def Growth (f : ℕ → ℝ) (C : ℝ) := ∀ k, |f k| ≤ C*2^k
def shifted (f : ℕ → ℝ) (l k : ℕ) := f (l+k)
def step (f : ℕ → ℝ) (k : ℕ) := f (k+1)-f k
def normalized (f : ℕ → ℝ) (k : ℕ) := f k / 2^k
variable {f : ℕ → ℝ} {C t : ℝ}

theorem Growth.nonneg (h : Growth f C) : 0 ≤ C :=
  (abs_nonneg _).trans (by simpa using h 0)

theorem Growth.shift (h : Growth f C) (l : ℕ) :
    Growth (DegreeTest.shifted f l) (C*2^l) := fun k => by
  rw [mul_assoc,← pow_add];exact h _

theorem Growth.difference (h : Growth f C) : Growth (DegreeTest.step f) (3*C) := by
  intro k
  have h₁ := h (k+1)
  rw [pow_succ] at h₁
  exact (abs_sub _ _).trans (by linarith only [h₁,h k])

theorem Growth.linear (h : Growth f C) (k : ℕ) :
    |normalized f k| ≤ C*((k:ℝ)+1) := by
  rw [normalized,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^k)]
  exact ((div_le_iff₀ (by positivity)).mpr (h k)).trans
    (le_mul_of_one_le_right h.nonneg (by simp))

theorem normalize_gen (f : ℕ → ℝ) (t : ℝ) :
    expGenerating (normalized f) (2*t) = expGenerating f t := by
  unfold expGenerating
  apply tsum_congr
  intro k
  rw [normalized,mul_pow]
  field_simp

theorem Growth.series (h : Growth f C) (t : ℝ) :
    Summable (fun k => t^k/(k.factorial:ℝ)*f k) := by
  convert expGenerating_summable (normalized f) C h.nonneg h.linear (2*t) using 1
  funext k
  rw [normalized,mul_pow]
  field_simp

theorem Growth.gen_deriv (h : Growth f C) (t : ℝ) :
    HasDerivAt (expGenerating f) (expGenerating (fun k => f (k+1)) t) t := by
  have he := (expGenerating_hasDerivAt (normalized f) C h.nonneg h.linear (2*t)).comp t
    ((hasDerivAt_id' t).const_mul 2)
  simp only [mul_one,Function.comp_def,normalize_gen] at he
  convert he using 1
  simp only [expGenerating,← tsum_mul_right]
  apply tsum_congr
  intro k
  rw [normalized,mul_pow,pow_succ (2:ℝ)]
  field_simp

theorem Growth.derivative (h : Growth f C) (t : ℝ) :
    HasDerivAt (poissonAverage f) (poissonAverage (step f) t) t := by
  have hh := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul (h.gen_deriv t)
  have hs : Summable (fun k : ℕ => t^k/(k.factorial:ℝ)*f (k+1)) :=
    (show Growth (fun k => f (k+1)) (C*2) from fun k => by
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h (k+1)).series t
  have hd : expGenerating (step f) t =
      expGenerating (fun k => f (k+1)) t - expGenerating f t := by
    simp only [expGenerating,step,mul_sub,hs.tsum_sub (h.series t)]
  change HasDerivAt (poissonAverage f) _ t at hh
  convert hh using 1
  rw [poissonAverage,hd]
  simp only [Function.comp_apply]
  ring

end DegreeTest
end Visibility
