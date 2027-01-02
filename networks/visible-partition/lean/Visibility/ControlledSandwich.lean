module
public import Visibility.DriftChain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

variable {J K : Eval X} {C D : ℝ}

/-- Discrete counterpart of the increment bound, conditional on variance
and posterior drift estimates for the two old observation experiments. -/
theorem controlled_variance (hk : 0 < k) (hC : 0 ≤ C) (hd : 0 ≤ D)
    (h : Controls W (copies V k) J) (g : Controls (later W V k) (copies V k) K)
    (hc : ∀ Q, excess V J Q ≤ C*excess V V.info Q)
    (gc : ∀ Q, excess V K Q ≤ C*excess V V.info Q)
    (hv : VarianceBound P (later W V k) D)
    (gv : VarianceBound P (later (later W V k) V k) D)
    (hb : ∀ x y, |V.direct x y| ≤ B) :
    signalVariance P (later W V k) V ≤
      3*variation P W V k ^ 2 +
      (2*k*B^2 + 3*(D*(k*(2*B)^2+C*variation P W V k)))/(k:ℝ)^2 := by
  apply batch_variance P W V hb hk
  · apply (cost_control P W V h hc hd hv hb).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (mean_rises P (later W V k) V k) le_rfl) hC)) hd
  · apply (cost_control P (later W V k) V g gc hd gv hb).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (mean_rises P W V k)) hC)) hd

end MarkFlow
end Visibility
