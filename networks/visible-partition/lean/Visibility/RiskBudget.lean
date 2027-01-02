module
public import Visibility.RareScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

theorem risk_charge (hc : Budget W V C) (hd : 0 ≤ D)
    (h : ScoreRisk V B) (hv : VarianceBound P (later W V k) D) :
    costVariance P W V k ≤ D*(k*B+C*(fieldMean P (later W V k) V-fieldMean P W V)) := by
  obtain ⟨J,hJ,he⟩ := hc
  rw [← block_variance]
  exact (hv _).trans (mul_le_mul_of_nonneg_left
    ((response_split P W (copies V k)).trans
      (add_le_add (fresh_risk P W V h k) (history_control P W V (hJ k) he))) hd)

theorem risk_variance (hk : 0 < k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : Budget W V C) (g : Budget (later W V k) V C)
    (hv : VarianceBound P (later W V k) D)
    (gv : VarianceBound P (later (later W V k) V k) D)
    (hb : ScoreRisk V B) :
    signalVariance P (later W V k) V ≤
      3*variation P W V k ^ 2 +
      (2*k*B + 3*D*(k*B+C*variation P W V k))/(k:ℝ)^2 := by
  let F := later W V k
  have h₁ := risk_charge P W V h hd hb hv
  have h₂ := risk_charge P F V g hd hb gv
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mean_rises P W V k) hc) hd
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mean_rises P F V k) hc) hd
  have he := score_sandwich P W V hb k (fieldMean P F V)
  rw [centered_cost,centered_cost P W] at he
  obtain ⟨hl,hr⟩ := block_bias P W V k
  have hp : 0 < (k:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne',signalVariance]
  unfold F at *
  unfold variation at *
  linarith only [h₁,h₂,h₃,h₄,he,hl,hr]

end MarkFlow
end Visibility
