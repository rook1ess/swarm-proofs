module
public import Visibility.UniformCharges

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

omit [DecidableEq L] in
theorem shift_unit (ht : 0 < t) (hb : 0 < b) {D : ℝ} (hD : 0 ≤ D)
    (n : ℕ) [NeZero n] (f : C(Msg L,ℝ)) (hf : ‖f‖ ≤ 1) :
    2*((‖W.kernelTest f‖+2*(‖f‖+2*1)) * (2*b*exp (t*b)*(t/(n+1))))^2 ≤
      shiftUnit t b * √(1/n+D) := by
  have h := (W.test_norm f).trans hf
  apply le_trans _ (mul_le_mul_of_nonneg_left (inverse_sqrt hD n).2
    (show 0 ≤ shiftUnit t b by unfold shiftUnit; positivity))
  rw [shiftUnit,mul_assoc (2:ℝ) (_^2),← mul_pow]
  rw [mul_assoc (1+2*(1+2*1):ℝ),mul_assoc (2*b*exp (t*b)),← mul_div_assoc t,mul_one]
  gcongr
  simp

omit [DecidableEq L] in
theorem residual_unit_cont (b d : ℝ) (hp : 0 < ρ) :
    Continuous (fun s => residualUnit M s b d ρ) := by
  have h (t : ℝ) : ρ * exp (-(t*b)) ≠ 0 := by positivity
  have h' (t : ℝ) : (ρ * exp (-(t*b)))^2 ≠ 0 := by positivity
  unfold residualUnit moveUnit resSize testMove rootUnit coordScale
    cavityCap burdenCap diagonalCost listScale scaleSum
  dsimp only
  fun_prop (disch := first | exact h | exact h' | (intro x; positivity) | positivity)

theorem full_rate (ht : 0 < t) (sm : Small (oldDensity n t/n) b) (hb : 1 ≤ b)
    (hd : 0 < d) (hp : 0 < ρ) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (f : C(Msg L,ℝ)) (hf : ‖f‖ ≤ 1)
    (hl : ∀ u v, |f u-f v| ≤ distance₁ u v) :
    W.fullEval M (n := n+1) t (fun P => W.discrepancy M t f (emp P) ^ 2) ≤
    (2*residualUnit M (oldDensity n t) b d ρ + shiftUnit t b) *
      √(1/n+W.meanDependence M t (n+1)) := by
  have hD : 0 ≤ W.meanDependence M t (n+1) :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => dependence_nonneg _ _ _
  apply (W.full_residual M ht sm hb hd hp hw hρ f zero_le_one (fun u v => by simpa using hl u v)).trans
  rw [add_mul (2*residualUnit ..),mul_assoc 2 (residualUnit ..),residualCap]
  exact add_le_add (mul_le_mul_of_nonneg_left (W.deleted_unit M hp hD f hf) two_pos.le)
    (W.shift_unit ht sm.hpos hD n f hf)

end Side
end Visibility
