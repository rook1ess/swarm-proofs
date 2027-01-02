module
public import Visibility.WalkExchange

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable (h : Exchange M S Z μ ν)


theorem empty (μ ν : Law L) : draws μ 0 = draws ν 0 := by
  unfold draws
  congr 1
  funext i
  exact Fin.elim0 i

theorem head_linear (w : Children L k) (u v a : Msg L) :
    value M (prepend a w) u v =
      linearTest (weight M w v • productField M u (send M w v)) a := by
  simpa only [one_mul] using value_linear M w u v a 1

include h

theorem same_mass (k : ℕ) (u v : Msg L) :
    (∫ w, value M w u v ∂draws μ k) = ∫ w, value M w u v ∂draws ν k := by
  induction k generalizing u with
  | zero => rw [empty μ ν]
  | succ k ih =>
    apply replace M h (value_path M u v)
    · intro w _
      simp_rw [head_linear]
      rw [M.linear_mean h.left,M.linear_mean h.right]
    intro a _
    simp_rw [value_prepend]
    rw [integral_const_mul,integral_const_mul,ih]

theorem same_log (k : ℕ) (a b : Msg L) (hu : u ∈ Z) (hv : v ∈ S) {r : ℝ} (hr : 0 < r) :
    (∫ w, value M w a b * log (r * value M w u v) ∂draws μ k) =
    ∫ w, value M w a b * log (r * value M w u v) ∂draws ν k := by
  induction k generalizing a u r with
  | zero => rw [empty μ ν]
  | succ k ih =>
    apply replace M h
    · exact (value_path M a b).mul ((continuous_const.mul (value_path M u v)).log
        (fun w => (mul_pos hr (value_pos M w _ _)).ne'))
    · intro w hw
      simp_rw [value_linear M w u v _ r,head_linear M w a b]
      exact h.slot M hu hv hw hr _
    intro z hz
    simp_rw [value_prepend,← mul_assoc r,mul_assoc (M.link z a)]
    rw [integral_const_mul,integral_const_mul,ih _ (h.reflect hz hu) (mul_pos hr (M.link_pos _ _))]

theorem same_cross (k : ℕ) (a b : Msg L) (hu : u ∈ Z) (hv : v ∈ S) :
    (∫ w, value M w a b * log (value M w u v) ∂draws μ k) =
    ∫ w, value M w a b * log (value M w u v) ∂draws ν k := by
  simpa only [one_mul] using same_log M h k a b hu hv zero_lt_one

end Walk
end Visibility
