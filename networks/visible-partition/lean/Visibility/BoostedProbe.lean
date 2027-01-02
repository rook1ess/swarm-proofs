module
public import Visibility.SiteMixture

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

variable [NeZero n] (Q : FiniteLaw (Labels n L)) (H : Side L Y) (R : Side L Z)

def gapInfo (W : Side X Y) := excess W W.info

theorem gap_nonneg : 0 ≤ gapInfo W P := sub_nonneg.mpr (W.info_mono P W.kernel)

theorem band_exists (C : ℝ) :
    ∃ a B : ℝ, 0 < a ∧ C ≤ B ∧ Band H a B := by
  obtain ⟨D,_,h⟩ := H.direct_bound
  refine ⟨exp (-D),max C (exp D),exp_pos _,le_max_left _ _,?_⟩
  intro y x
  have hu : exp (H.direct x y) = intensity H y x := exp_log (intensity_pos _ _ _)
  rw [← hu]
  exact ⟨exp_le_exp.mpr (abs_le.mp (h x y)).1,
    (exp_le_exp.mpr (abs_le.mp (h x y)).2).trans (le_max_right _ _)⟩

variable [Nonempty L] [DecidableEq L]

def boost := fair (Side.empty L) (fair H noisy)
def rankCost (L : Type*) [Fintype L] := 640/(scale L)^2

theorem boost_retains (n : ℕ) [NeZero n] : Retains (site (boost H) n) (1/2) :=
  site_retains _ _

theorem boost_rank : Side.burden Q ≤ rankCost L * gapInfo (site (boost H) n) Q := by
  have h₁ := fair_gain Q H noisy
  have h₂ := fair_gain Q (Side.empty L) (fair H noisy)
  have h₃ : scale L^2*Side.burden Q ≤ 40*gapInfo (site noisy n) Q :=
    (gain_bounds Q uniform_full (SBM.labelsAt n)).1
  have hp := sq_pos_of_pos (scale_pos L)
  rw [rankCost,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  unfold boost gapInfo at *
  linarith only [h₁,h₂,h₃]

theorem boost_value :
    (site (boost H) n).info Q =
      4⁻¹*(site H n).info Q + 4⁻¹*(site noisy n).info Q := by
  have hz : (site (Side.empty L) n).info Q = 0 := by
    rw [site,randomMark,mixture_info]
    apply Eq.trans _ ((uniform (Fin n)).expect_const 0)
    apply expect_congr
    intro i
    change (Side.empty (Labels n L)).info Q = 0
    have he : Q.output (Side.empty (Labels n L)).kernel = (Side.empty (Labels n L)).base := by
      apply weights_ext
      intro y
      exact Q.expect_const _
    rw [Side.info,price,he,KL]
    simp only [div_self ((Side.empty _).full _).ne',log_one,expect_const]
  rw [boost,site_value,site_value,hz]
  ring

end MarkFlow
end Visibility
