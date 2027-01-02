module
public import Visibility.MarkMoments

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable [Nonempty L] [DecidableEq L] {p : FiniteLaw I} (hp : ∀ i, 0 < p.weight i) (U : I → X → L)

omit [Nonempty L] in
theorem unit_dependence (p : FiniteLaw I) :
    dependence p U P ≤ 1 := by
  apply (one_reveal p U P).trans
  apply (sub_le_self _ (precision_nonneg _ _ _)).trans
  apply le_trans _ (p.expect_const _).le
  apply expect_mono
  intro i
  apply le_trans _ ((marginal P (U i)).expect_const _).le
  exact expect_mono _ fun _ => precision_le _ _ _

omit [Nonempty L] in
theorem limited_dependence (p : FiniteLaw I) : Limited (dependence p U) :=
  ⟨1,zero_le_one,fun Q => by rw [abs_of_nonneg (dependence_nonneg _ _ _)];exact unit_dependence Q U p⟩

def randomMark (H : Side L Y) := mixture hp (fun i => along H (U i))

theorem gain_sum :
    let R := randomMark hp U (noisy (L := L))
    excess R R.info P = p.expect fun i => p.expect fun j => ∑ b, ∑ a,
      contribution P (along noisy (U i)) (along noisy (U j)) a b := by
  dsimp only [randomMark,excess]
  rw [mixture_gain]
  apply expect_congr
  intro i
  apply expect_congr
  intro j
  rw [interaction,Finset.sum_comm]

theorem gain_bounds :
    let R := randomMark hp U (noisy (L := L))
    scale L^2 * dependence p U P ≤ 40*excess R R.info P ∧
    excess R R.info P ≤ scale L^2 * dependence p U P := by
  dsimp only
  rw [gain_sum,dependence]
  simp only [← expect_mul_left,Finset.mul_sum]
  constructor
  · exact expect_mono _ fun i => expect_mono _ fun j => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun a _ => (noisy_calibration P (U i) (U j) a b).1
  · exact expect_mono _ fun i => expect_mono _ fun j => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun a _ => (noisy_calibration P (U i) (U j) a b).2

def curvature (a z : ℝ) := a*observed P W V a (excess V V.info) z

theorem curvature_bounds {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    let R := randomMark hp U (noisy (L := L))
    let D := observed P W R a (dependence p U) z
    scale L^2 * (a*D) ≤ 40*curvature P W R a z ∧
    curvature P W R a z ≤ scale L^2 * (a*D) := by
  let R := randomMark hp U (noisy (L := L))
  have hb := Limited.difference R (F := R.info) (bound_exists R)
  have hd := limited_dependence U p
  have hlo := observed_compare P W R ha hz hd hb (fun Q => (gain_bounds Q hp U).1)
  have hhi := observed_compare P W R ha hz hb hd (C := 1)
    (fun Q => by rw [one_mul];exact (gain_bounds Q hp U).2)
  rw [one_mul] at hhi
  dsimp only [curvature]
  rw [mul_left_comm (scale L^2),mul_left_comm (40:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hlo ha,mul_le_mul_of_nonneg_left hhi ha⟩

end MarkFlow
end Visibility
