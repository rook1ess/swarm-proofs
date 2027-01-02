module
public import Visibility.FairExperiment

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

theorem site_condition (F : Eval (Labels n L)) :
    condition (site (fair H R) n).kernel F Q =
      2⁻¹*condition (site H n).kernel F Q + 2⁻¹*condition (site R n).kernel F Q := by
  simp only [site,randomMark,mixture_condition,← expect_mul_left,← expect_add]
  exact expect_congr _ fun i => fair_condition Q (along H (SBM.labelsAt n i))
    (along R (SBM.labelsAt n i)) F

theorem site_value :
    (site (fair H R) n).info Q = 2⁻¹*(site H n).info Q + 2⁻¹*(site R n).info Q := by
  simp only [site,randomMark,mixture_info,← expect_mul_left,← expect_add]
  exact expect_congr _ fun i => fair_info Q (along H (SBM.labelsAt n i))
    (along R (SBM.labelsAt n i))

theorem fair_gain_first {O : Type*} [Fintype O] (A : Side (Labels n L) O) :
    2⁻¹*excess (site R n) A.info Q ≤ excess (site (fair H R) n) A.info Q := by
  rw [excess,excess,site_condition]
  linarith only [A.info_mono Q (site H n).kernel]

theorem fair_gain :
    4⁻¹*excess (site R n) (site R n).info Q ≤
      excess (site (fair H R) n) (site (fair H R) n).info Q := by
  have he := fair_gain_first Q H R (site (fair H R) n)
  rw [excess,interaction_symm] at he
  have hg := fair_gain_first Q H R (site R n)
  unfold excess at *
  linarith only [hg,he]

theorem empty_condition (F : Eval X) :
    condition (Side.empty X).kernel F P = F P := by
  have hh (u) : P.posterior (Side.empty X).kernel u = P := by
    have he (x) : ((Side.empty X).kernel x).weight u = 1 := by simp [Side.empty,uniform]
    have ho : (P.output (Side.empty X).kernel).weight u = 1 := by
      change P.expect (fun x => ((Side.empty X).kernel x).weight u) = 1
      simp only [he,expect_const]
    apply weights_ext
    intro x
    have h := P.bayes (Side.empty X).kernel x u
    rwa [ho,he,mul_one,one_mul] at h
  simp only [condition,hh,expect_const]

theorem site_retains (n : ℕ) [NeZero n] :
    Retains (site (fair (Side.empty L) H) n) (1/2) := by
  apply retains_site
  intro i Q F h
  change 1/2*F Q ≤ condition (fair (Side.empty _) (along H (SBM.labelsAt n i))).kernel F Q
  rw [fair_condition,empty_condition,one_div]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (expect_nonneg _ fun _ => h _))

end MarkFlow
end Visibility
