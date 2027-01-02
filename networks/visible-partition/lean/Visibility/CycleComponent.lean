module
public import Visibility.TraceDecision
public import Visibility.AmplitudeChange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Mother DegreeTest Quadrature
variable {A : Type*} [Fintype A] (P : Mother A) (R : Hidden A)

def probeWeight (k : ℕ) := P.component R (k+2)

theorem probe_unit (h : P.Strong) : UnitWeight (probeWeight P R) := by
  intro k
  have hr := P.effective_active R (k+2)
  have hp := P.amplitude_pos R
  exact ⟨mul_nonneg hp.le hr.zero,(mul_le_of_le_one_right hp.le hr.one).trans
    ((P.amplitude_small R h).trans (by norm_num))⟩

theorem component_series :
    HasSum (fun k => P.cycleMass k * probeWeight P R k ^ 2) 1 := by
  have h := P.angle_series R R
  rw [P.angle_self,← hasSum_nat_add_iff' 2] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,P.pair_zero,P.pair_one,zero_mul,
    add_zero,sub_zero,P.pair_shift,← sq] at h
  exact h

theorem leading_series {w : ℕ → ℝ} (hw : UnitWeight w) :
    HasSum (fun k => P.cycleMass k * w k) (leading P w) := by
  have he (i) := (hw.growth.has_sum (P.rate i)).mul_left (P.w i^2)
  have hh := expect_series P.prior (f := fun k i => P.w i^2*(pois (P.rate i) k*w k))
    (g := fun i => P.w i^2*poissonAverage w (P.rate i)) he
  simp only [← mul_assoc,expect_mul_right] at hh
  exact hh

theorem leading_one (h : P.Strong) :
    leading P (fun k => probeWeight P R k ^ 2) = 1 :=
  (leading_series P (probe_unit P R h).square).unique (component_series P R)

theorem active_mass (k : ℕ) :
    P.cycleMass k * P.effective R (k+2) =
      P.prior.expect (fun i => P.w i^2 * R.r i * pois (P.rate i) k) := by
  have hp := P.mean_pos
  rw [← P.pair_shift,pairMass,effective]
  rw [div_mul_eq_mul_div,mul_right_comm,P.posterior_expect,← expect_mul_right,← expect_div]
  apply expect_congr
  intro i
  rw [mul_right_comm (pois _ _),falling_pois,rate,mul_pow]
  field_simp

end Weighted
end Visibility
