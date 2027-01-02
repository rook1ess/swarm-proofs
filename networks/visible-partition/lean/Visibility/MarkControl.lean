module
public import Visibility.MutualSquare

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

variable {a b : ℝ}

theorem relative_square (ha : 0 < a) (h : Band W a b) (y : Y) (z : Z) :
    joint P W V y z * (response P W V y z - V.score P z)^2 ≤
    4*(1+b/a)*contribution P W V y z := by
  have hj : 0 < joint P W V y z := (W.append V).output_pos P (y,z)
  have hs : 0 < separate P W V y z := mul_pos (W.output_pos P y) (V.output_pos P z)
  have hh := log_square (div_pos hj hs) (ratio_box P W V ha h y z)
  have he := mul_le_mul_of_nonneg_left hh hs.le
  rw [← mul_assoc,mul_div_cancel₀ _ hs.ne',mul_left_comm (separate P W V y z) (4*_)] at he
  rw [response_relative];exact he

theorem history_mutual (ha : 0 < a) (h : Band W a b) :
    historyVariance P W V ≤ 4*(1+b/a)*excess V W.info P := by
  let f := fun yz : Y × Z => (response P W V yz.1 yz.2 - V.score P yz.2)^2
  have he : historyVariance P W V ≤ (P.output (W.append V).kernel).expect f := by
    rw [output_expect]
    apply expect_mono
    intro x
    change _ ≤ ((W.kernel x).bind fun _ => V.kernel x).expect f
    rw [expect_bind,swap_expect]
    exact expect_mono _ fun z => covariance_le _ _ (V.score P z)
  apply he.trans
  rw [excess,interaction_symm,interaction,expect,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => relative_square P W V ha h y z

def Retains (W : Side X Y) (c : ℝ) : Prop :=
  ∀ (Q : FiniteLaw X) (F : Eval X), (∀ Q, 0 ≤ F Q) → c*F Q ≤ condition W.kernel F Q

theorem mark_controls (ha : 0 < a) (h : Band W a b) (hc : 0 < C) (hr : Retains W C) :
    Controls W V (fun Q => (4*(1+b/a)/C)*W.info Q) := by
  intro Q
  apply (history_mutual Q W V ha h).trans
  have hh := hr Q (excess V W.info) (fun G => sub_nonneg.mpr (W.info_mono G V.kernel))
  have hb : 0 < b := by
    have hx := h (Classical.choice (inhabited W.base)) (Classical.choice (inhabited Q))
    exact ha.trans_le (hx.1.trans hx.2)
  rw [drift_mul,drift]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4*(1+b/a)/C))
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']

end MarkFlow
end Visibility
