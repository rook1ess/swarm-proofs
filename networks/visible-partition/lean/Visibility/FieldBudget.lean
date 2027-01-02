module
public import Visibility.FieldCurvature

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

open ReplicaMetric SBM Astra.Binary
variable {n : ℕ} [NeZero n] [DecidableEq L] (M : SBM L) (R : Side L Y) (H : Side L Z)
  {t b d r : ℝ}

variable [Nonempty L]

def kappa (t : ℝ) (n : ℕ) [NeZero n] :=
  let A := site (noisy (L := L)) n
  (n:ℝ)*R.fullEval M t (excess A A.info)

theorem kappa_eq (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    kappa M R t n = bending M R noisy sm hu 0 := by
  rw [bending,curvature,observed_zero,kappa,R.full_append M sm hu]
  rfl

theorem kappa_deriv (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    HasDerivAt (score M R noisy sm hu) (kappa M R t n) 0 := by
  rw [kappa_eq M R sm hu]; exact score_deriv M R noisy sm hu 0

theorem convert_error {x y D m K V : ℝ}
    (hx : 0 < x) (hy : y=x+1) (hx' : 1 ≤ x)
    (hm : 0 < m) (hk : 0 ≤ K) (hv : 0 ≤ V) (h : m^2*(y*D) ≤ 40*K) :
    √(1/x+D)+V ≤ (1+√(2+40/m^2))*(√((1+K)/y)+V) := by
  have hp : 0 < y := by linarith
  have hD : y*D ≤ 40/m^2*K := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (y*D)];exact h
  have hb : (1/x+D)*y ≤ (2+40/m^2)*(1+K) := by
    rw [add_mul,one_div,inv_mul_eq_div]
    have hl : y/x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
    linarith only [hD,hl,hk,show 0 ≤ 40/m^2 by positivity]
  have he := sqrt_le_sqrt ((le_div_iff₀ hp).mpr hb)
  rw [mul_div_assoc,sqrt_mul (by positivity)] at he
  rw [add_mul,one_mul,mul_add]
  linarith only [he,mul_nonneg (sqrt_nonneg (2+40/m^2)) hv,sqrt_nonneg ((1+K)/y)]

def factor (L : Type*) [Fintype L] := 1+√(2+40/(scale L)^2)

theorem score_error (sm : Small (t/(↑(n+1:ℕ):ℝ)) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (S : Finset (L → ℝ)) :
    √(1/n+R.meanDependence M t (n+1)) + graphVariance M R t (n+1) S ≤
    factor L*(√((1+kappa M R t (n+1))/(↑(n+1:ℕ):ℝ)) + graphVariance M R t (n+1) S) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hv : 0 ≤ graphVariance M R t (n+1) S := by
    rw [variance_eq M R sm hu]
    exact varianceSum_nonneg _ _ _
  rw [kappa_eq M R sm hu]
  exact convert_error (Nat.cast_pos.mpr hn) (Nat.cast_succ _) (by exact_mod_cast hn)
    (scale_pos L) (curvature_range M R sm hu le_rfl).1 hv (curvature_at_origin M R sm hu).1

end MarkFlow
end Visibility
