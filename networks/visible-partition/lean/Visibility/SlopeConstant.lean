module
public import Visibility.UnpinnedEntropy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin SBM Astra.Binary
variable [DecidableEq L] {Y : Type*} [Fintype Y] {n : ℕ} [NeZero n]
  (M : SBM L) (W : Side L Y) (K : Labels n L → FiniteLaw Y) {t : ℝ}

open GraphKL

def slopeFactor (T d b q : ℝ) :=
  T*edgeCost d b + ((2*b+1)^2/2 + GraphKL.width d b*b/2*q)

theorem factor_nonneg {T : ℝ} (hT : 0 < T) (hd : 0 < d) (hb : 1 ≤ b) (q : ℕ) :
    0 ≤ slopeFactor T d b q := by
  have hp := zero_lt_one.trans_le hb
  have hw := GraphKL.width_pos hd hp
  have hc := GraphKL.cost_pos hd hp
  unfold slopeFactor; positivity

theorem independent_rate {T : ℝ} (hd : 0 < d) (hb : 1 ≤ b)
    (sm : Small (t/(↑(n+1:ℕ):ℝ)) b) (ht : t ≤ T)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    |graphSlope M W t (n+1) - W.fullEval M (n := n+1) t (fun Q => M.H (emp Q))| ≤
      slopeFactor T d b (Fintype.card L)*√(1/n+W.meanDependence M t (n+1)) := by
  have hp := sm.hpos
  have hc := GraphKL.cost_pos hd hp
  have hw' := GraphKL.width_pos hd hp
  let D := W.meanDependence M t (n+1)
  have hD : 0 ≤ D := expect_nonneg _ fun _ => expect_nonneg _ fun _ => dependence_nonneg _ _ _
  have hi : 1/(↑(n+1:ℕ):ℝ) ≤ √(1/n+D) := by
    rw [Nat.cast_succ]; exact (Side.inverse_sqrt hD n).1
  have hj : √D ≤ √(1/n+D) := sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have ht' : 0 < t := (div_pos_iff_of_pos_right (by positivity)).mp sm.pos
  apply (entropy_slope M W hd hb sm hw).trans
  rw [slopeFactor,add_mul,add_mul (_/2)]
  apply add_le_add
  · rw [mul_right_comm T,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ht hi (by positivity) (ht'.trans_le ht).le) hc.le
  apply add_le_add
  · rw [show (2*b+1)^2/(2*↑(n+1:ℕ)) = (2*b+1)^2/2*(1/↑(n+1:ℕ)) by ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  · rw [mul_assoc (_ / 2) (Fintype.card L:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity)

theorem combine_slope {A B C D E J V c k u : ℝ}
    (h : |A-B| ≤ c*J) (g : |B-C| ≤ u*D) (f : D+E ≤ k*(J+V))
    (he : 0 ≤ E) (hv : 0 ≤ V) (hc : 0 ≤ c) (hu : 0 ≤ u) :
    |A-C| + (D+E) ≤ (c + (u+1)*k)*(J+V) := by
  have ha := h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hc)
  have hb := g.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) hu)
  linarith only [abs_sub_le A B C,ha,hb,mul_le_mul_of_nonneg_left f hu,f]

end ReplicaMetric
end Visibility
