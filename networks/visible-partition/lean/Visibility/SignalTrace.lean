module
public import Visibility.CycleComponent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Mother DegreeTest Quadrature
variable {A : Type*} [Fintype A] (P : Mother A) (R : Hidden A) {w : ℕ → ℝ}

def extra (w : ℕ → ℝ) := P.prior.expect fun i => P.w i^2*R.r i*rootMark P w i

theorem extra_series (hw : UnitWeight w) :
    HasSum (fun k => P.cycleMass k * P.effective R (k+2) * w k) (extra P R w) := by
  have hh := expect_series P.prior
    (f := fun k i => (P.w i^2*R.r i)*(pois (P.rate i) k*w k))
    (g := fun i => (P.w i^2*R.r i)*poissonAverage w (P.rate i))
    (fun i => (hw.growth.has_sum (P.rate i)).mul_left (P.w i^2*R.r i))
  simp only [← mul_assoc,expect_mul_right] at hh
  simp only [active_mass]
  exact hh

theorem extra_one (h : P.Strong) :
    P.amplitude R * extra P R (probeWeight P R) = 1 := by
  apply ((extra_series P R (probe_unit P R h)).mul_left (P.amplitude R)).unique
  convert component_series P R using 1
  funext k
  unfold probeWeight component
  ring

theorem spin_square {r : ℝ} (hr : active r) :
    (ternary r).expect (fun x => Quadrature.sign x ^ 2) = r := by
  rw [ternary_mean hr]
  norm_num [Quadrature.sign]

def flow (P : Mother A) (i : A × Spin) := P.w i.1*Quadrature.sign i.2
def source (w : ℕ → ℝ) (i : A × Spin) := -R.a*tiltMass (P.child R) w i * flow P i

theorem hidden_rank (w : ℕ → ℝ) :
    residual P (P.child R) Prod.fst w = outer (source P R w) (flow P) := by
  ext i j
  rw [residual_entry,outer,Matrix.of_apply,source,flow,flow]
  simp only [child,signal]
  ring

theorem hidden_value (w : ℕ → ℝ) :
    ∑ i, source P R w i * flow P i = -(R.a * extra P R w) := by
  have he : ∑ i, source P R w i * flow P i =
      -R.a * (P.child R).prior.expect (fun i => P.w i.1^2 * rootMark P w i.1 *
        Quadrature.sign i.2 ^ 2) := by
    rw [expect,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [source,tiltMass,(child_extension P R).mark,rootMark,flow]
    ring
  rw [he,neg_mul]
  congr 2
  simp only [child,expect_bind,expect_mul_left,spin_square (R.valid _)]
  exact expect_congr _ fun _ => by ring

theorem child_residual [DecidableEq A] (h : P.Strong) (j : ℕ) :
    (residual P (P.child (original h R)) Prod.fst (probeWeight P R) ^
      (evenIndex j+3)).trace = 1 := by
  rw [hidden_rank,outer_trace,hidden_value,original_a]
  have he : extra P (original h R) (probeWeight P R) = extra P R (probeWeight P R) := rfl
  rw [he,extra_one P R h,even_abs,abs_neg,abs_one,one_pow]

end Weighted
end Visibility
