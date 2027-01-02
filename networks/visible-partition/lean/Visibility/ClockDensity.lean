module
public import Visibility.ObservedTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
universe v u
open Real Visibility.Star
variable {L : Type u} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open MarkFlow
variable [Nonempty L] {Z : Type*} [Fintype Z] (H : Side L Z)

variable {T U D s z : ℝ}

open GraphKL
variable (hd : 0 < d) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (sm : Small (t/n) b)


include hd hw in
omit [Nonempty L] [DecidableEq L] in
theorem clock_density_deriv (hz : 0 ≤ z) (ht : t ∈ Set.Ioo (0:ℝ) T) (hT : Small (T/n) b) :
    HasDerivAt (fun v => priceGraph M W H n v z) (clockSlope M W H n t z) t := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsm (u) (h : u ∈ Set.Ioo (0:ℝ) T) :=
    hT.reduce (div_pos h.1 hn) (div_le_div_of_nonneg_right h.2.le hn.le)
  have hu (a i) := (hw a i).2
  have hf (u) (h : u ∈ Set.Ioo (0:ℝ) T) : Limited (M.rawD (n := n) u) := by
    rw [← M.network_info (hsm u h) hu]
    exact bound_exists _
  have hc := rawCap_nonneg n hd hT.hpos
  have he := observed_test_deriv (M.iid n) (W.column n) (MarkFlow.site H n) hn.le hz ht hf
    (J := fun u Q => M.rawG u Q/n) (fun u h Q => M.raw_deriv (hsm u h) hu Q)
    (div_nonneg hc hn.le) (fun u h Q => by
      rw [abs_div,abs_of_pos hn]
      exact div_le_div_of_nonneg_right (raw_control M hd hw (hsm u h) Q) hn.le)
  rw [observed_div _ _ _ _ _ _ (F := M.rawG t) ⟨_,hc,raw_control M hd hw (hsm _ ht)⟩] at he
  rw [clockSlope,sq,← div_div]
  exact (he.div_const _).const_add _

omit [Nonempty L] [DecidableEq L] in
theorem clock_zero (n : ℕ) [NeZero n] (t : ℝ) :
    priceGraph M W H n t 0 = graphCost M W t n := by
  rw [priceGraph,field_zero,observed_zero,graphCost,Side.graphPrice,add_div]

omit [Nonempty L] [DecidableEq L] in
theorem clock_initial_slope (n : ℕ) [NeZero n] (t : ℝ) :
    clockSlope M W H n t 0 = graphSlope M W t n := by
  rw [clockSlope,observed_zero,graphSlope]

end ReplicaMetric
end Visibility
