module
public import Visibility.NoiseSpans

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable [Nonempty L] [DecidableEq L] {ρ : ℝ} {z u : Msg L}


open Astra.Binary

def gain (u : Msg L) (f : C(Msg L,ℝ)) := W.test f u-f u

omit [Nonempty L] [DecidableEq L] in
theorem gain_nonnegative (u : Msg L) (h : Supported f) : 0 ≤ gain W u f :=
  sub_nonneg.mpr (W.improves h _)

omit [Nonempty L] [DecidableEq L] in
theorem gain_expansion (u : Msg L) (h : Expansion f R) :
    gain W u f = ∑ y, W.weight y u*R u (W.posterior y u) := by
  obtain ⟨c,hc⟩ := h.affine u
  have he : W.test (linearTest c) u = f u := by
    rw [W.test_linear,hc,h.zero,add_zero]
  unfold gain
  rw [← he,Side.test,Side.test,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [hc,← mul_sub,add_sub_cancel_left]

omit [Nonempty L] [DecidableEq L] in
theorem gain_zero (u : Msg L) (h : Expansion f R) (hr : ∀ z v, 0 ≤ R z v)
    (he : gain W u f = 0) (y : Y) : R u (W.posterior y u) = 0 := by
  rw [gain_expansion W u h] at he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (W.weight_pos i u).le (hr u (W.posterior i u)))).mp he y
      (Finset.mem_univ _)
  exact (mul_eq_zero.mp hh).resolve_left (W.weight_pos y _).ne'

omit [Nonempty L] [DecidableEq L] in
theorem excess_nonnegative {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    0 ≤ excessCost x y r :=
  sub_nonneg.mpr (kl_support hx hy hr)

theorem rigid_gain (hu : Interior u) (x y : Msg L) (he : gain noisy u (markRem M x y) = 0) :
    ∃ r, ∀ a, M.field a y = r*M.field a x := by
  let r := M.link y u/M.link x u
  have hh := gain_zero noisy u (mark_expansion M x y) (fun z v =>
    excess_nonnegative (M.link_pos _ _) (M.link_pos _ _)
      (div_pos (M.link_pos _ _) (M.link_pos _ _))) he
  refine ⟨r,spans_multiple hu (fun a => M.field a y) (fun a => M.field a x) r ?_⟩
  intro i
  rw [M.link_linear,M.link_linear,M.link_comm _ y,M.link_comm _ x]
  exact kl_rigid (M.link_pos _ _) (M.link_pos _ _) (div_pos (M.link_pos _ _) (M.link_pos _ _))
    (sub_eq_zero.mp (hh i)).symm

end Ordered
end Visibility
