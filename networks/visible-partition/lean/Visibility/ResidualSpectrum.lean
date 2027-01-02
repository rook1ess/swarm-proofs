module
public import Visibility.ProjectionSplit
public import Visibility.PositiveTrace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Matrix Unitary Real
variable {A L : Type*} [Fintype A] [Fintype L] [DecidableEq L]
    (P : Mother A) (M : SBM L) (ρ : L → A) (w : ℕ → ℝ)

theorem trace_eigen {H : Matrix L L ℝ} (h : H.IsHermitian) (k : ℕ) :
    (H^k).trace = ∑ i, h.eigenvalues i ^ k := by
  have he := congrArg (fun B : Matrix L L ℝ => (B^k).trace) h.spectral_theorem
  rw [← map_pow,conjStarAlgAut_apply,diagonal_pow,trace_mul_cycle,
    coe_star_mul_self,one_mul,trace_diagonal] at he
  simpa only [RCLike.ofReal_real_eq_id,Function.id_comp,Pi.pow_apply] using he

def squareRoot := diagonal fun i => sqrt (tiltMass M w i)
def halfResidual : Matrix L L ℝ := Matrix.of fun i j =>
  sqrt (tiltMass M w i)*(M.kernel i j-P.w (ρ i)*P.w (ρ j))

theorem half_product (hw : UnitWeight w) :
    squareRoot M w * halfResidual P M ρ w = residual P M ρ w := by
  ext i j
  rw [squareRoot,diagonal_mul,halfResidual,of_apply,← mul_assoc,← sq,sq_sqrt (tilt_nonneg M hw i),
    residual_entry]

theorem symmetric_product : (halfResidual P M ρ w * squareRoot M w).IsHermitian := by
  rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [transpose_apply,squareRoot,mul_diagonal,mul_diagonal,halfResidual,of_apply,of_apply,
    M.symmetric j i]
  ring

theorem residual_spectrum (hw : UnitWeight w) :
    ∃ f : L → ℝ, ∀ k : ℕ, (residual P M ρ w ^ (k+1)).trace = ∑ i, f i ^ (k+1) := by
  refine ⟨(symmetric_product P M ρ w).eigenvalues,fun k => ?_⟩
  rw [← half_product P M ρ w hw,trace_cycle]
  exact trace_eigen _ _

end Weighted
end Visibility
