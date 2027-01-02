module
public import Visibility.PooledRadius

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

variable (S : Finset (L → ℝ))

theorem signal_pair (μ ν ξ : Law L) :
    signal hd S (gap μ ν) ≤ signal hd S (gap μ ξ)+signal hd S (gap ν ξ) := by
  have h (f : C(Msg L,ℝ)) :
      |gap μ ν f| ≤ |gap μ ξ f| + |gap ν ξ f| := by
    rw [gap_eval,gap_eval,gap_eval,abs_sub_comm (∫ u, f u ∂ν.toMeasure)
      (∫ u, f u ∂ξ.toMeasure)]
    exact abs_sub_le _ _ _
  rw [signal,signal,signal,add_add_add_comm _ _ (∑ a, |gap ν ξ (position a)|),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum fun _ _ => h _) (Finset.sum_le_sum fun _ _ => h _)

theorem sum_abs_sq {I : Type*} (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s, |f i|)^2 ≤ s.card * ∑ i ∈ s, f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |f i|)

theorem signal_sq (D : Dual L) :
    signal hd S D ^ 2 ≤
    2*Fintype.card L * ∑ a, D (position a) ^ 2 +
    2*S.card * ∑ g ∈ S, D (entropyTest hd g) ^ 2 := by
  have h₁ := Pin.abs_sum_bound (fun a => D (position a))
  have h₂ := sum_abs_sq S (fun g => D (entropyTest hd g))
  unfold signal
  linarith only [h₁,h₂,sq_nonneg ((∑ a, |D (position a)|)-(∑ g ∈ S, |D (entropyTest hd g)|))]

def spread (f : C(Msg L,ℝ)) :=
  p.expect fun i => gap (m i) (pooled p m) f ^ 2

def signalsVariance :=
  2*Fintype.card L * ∑ a, spread p m (position a) +
    2*S.card * ∑ g ∈ S, spread p m (entropyTest hd g)

theorem signal_variance :
    p.expect (fun i => signal hd S (gap (m i) (pooled p m)) ^ 2) ≤ signalsVariance p m hd S := by
  apply (expect_mono p (fun _ => signal_sq hd S _)).trans_eq
  rw [expect_add,expect_mul_left,expect_mul_left,expect_fintype_sum]
  unfold signalsVariance spread
  congr 2
  simp only [expect,Finset.mul_sum];rw [Finset.sum_comm]

theorem spread_center (f : C(Msg L,ℝ)) (a : ℝ) :
    spread p m f ≤ p.expect (fun i => (action (m i) f - a)^2) := by
  let X := fun i => action (m i) f
  have he (i) : gap (m i) (pooled p m) f = X i-p.expect X := by
    rw [pooled_gap]
    change p.expect (fun j => X i-X j) = _
    rw [expect_sub,expect_const]
  have hi (i) :
      (X i-p.expect X)^2 = (X i-a)^2 - (2*(p.expect X-a))*X i + (p.expect X^2-a^2) := by ring
  rw [spread]
  simp only [he,hi,expect_add,expect_sub,expect_mul_left,expect_const]
  change p.expect (fun i => (X i-a)^2) - _ + _ ≤ p.expect (fun i => (X i-a)^2)
  linarith only [sq_nonneg (p.expect X-a)]

end ReplicaMetric
end Visibility
