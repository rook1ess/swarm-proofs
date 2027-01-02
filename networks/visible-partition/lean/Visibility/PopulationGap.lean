module
public import Visibility.PooledRadius
public import Visibility.ProbeVariance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory Pin
variable {X Y : Type*} [Fintype X] [Fintype Y] (p : FiniteLaw X) (m : X → Law L)
  (M : SBM L) (W : Side L Y) {t : ℝ} (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

variable (S : Finset (L → ℝ)) (ht : 0 ≤ t)

theorem paired_square {U V : X → ℝ} (hU : ∀ i, 0 ≤ U i)
    (h : ∀ i, U i ≤ V i + p.expect V) :
    p.expect (fun i => U i ^ 2) ≤ 4*p.expect (fun i => V i ^ 2) := by
  have hi (i) : U i ^ 2 ≤ 2*V i ^ 2 + 2*p.expect V ^ 2 := by
    have hh := pow_le_pow_left₀ (hU i) (h i) 2
    linarith only [hh,sq_nonneg (V i-p.expect V)]
  apply (expect_mono _ hi).trans
  rw [expect_add,expect_mul_left,expect_const]
  linarith only [p.sq_expect_le_expect_sq V]

def dispersion (b r : ℝ) :=
  p.expect fun i => radius (gap (m i) (pooled p m)) hd b r ^ 2

def defectCost (b r : ℝ) :=
  p.expect fun i => radius (errorMap M W ht (m i)) hd b r ^ 2

include hb hr
theorem dispersion_le {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ μ ν, radius (gap μ ν) hd b r ≤
      C*signal hd S (gap μ ν) +
        4*(radius (errorMap M W ht μ) hd b r + radius (errorMap M W ht ν) hd b r)) :
    dispersion p m hd b r ≤ 8*C^2 * signalsVariance p m hd S + 128*defectCost p m M W hd ht b r := by
  let A := fun i => signal hd S (gap (m i) (pooled p m))
  let E := fun i => radius (errorMap M W ht (m i)) hd b r
  let V := fun i => C*A i+4*E i
  have he (i j) : radius (gap (m i) (m j)) hd b r ≤ V i + V j := by
    apply (h (m i) (m j)).trans
    have hs := mul_le_mul_of_nonneg_left (signal_pair hd S (m i) (m j) (pooled p m)) hc
    unfold V A E
    linarith only [hs]
  have hi (i) : radius (gap (m i) (pooled p m)) hd b r ≤ V i + p.expect V := by
    apply (pooled_distance p m hd hb hr i).trans
    apply (expect_mono p (he i)).trans_eq
    rw [expect_add,expect_const]
  apply (paired_square p (fun _ => radius_nonneg _ hd hb hr) hi).trans
  have hv (i) : V i ^ 2 ≤ 2*C^2*A i ^ 2 + 32*E i ^ 2 := by
    unfold V;linarith only [sq_nonneg (C*A i-4*E i)]
  apply (mul_le_mul_of_nonneg_left (expect_mono p hv) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [expect_add,expect_mul_left,expect_mul_left]
  have h₁ := mul_le_mul_of_nonneg_left (signal_variance p m hd S) (sq_nonneg C)
  unfold A E defectCost
  linarith only [h₁]

end ReplicaMetric
end Visibility
