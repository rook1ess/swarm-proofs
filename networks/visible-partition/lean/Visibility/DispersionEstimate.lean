module
public import Visibility.PopulationControls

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

variable (S : Finset (L → ℝ)) (ht : 0 ≤ t) {T C K B : ℝ}

include hb hr
theorem dispersion_estimate (hst : t ≤ T) (hu : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hS : ∀ g ∈ S, Box d b g) (hC : 0 ≤ C)
    (h : ∀ μ ν, radius (gap μ ν) hd b r ≤
      C*signal hd S (gap μ ν) +
        4*(radius (errorMap M W ht μ) hd b r + radius (errorMap M W ht ν) hd b r))
    (he : ∀ a, spread p m (position a) ≤ 4*B)
    (hv : varianceSum p m S ≤ B) (hdc : defectCost p m M W hd ht b r ≤ K*B) :
    dispersion p m hd b r + radius (errorMap M W ht (pooled p m)) hd b r ^ 2 ≤
      fluctuationCost T b C K (Fintype.card L) S.card*B := by
  let D := dispersion p m hd b r
  have hD : 0 ≤ D := expect_nonneg _ fun _ => sq_nonneg _
  have h₁ : D ≤ (8*C^2*(8*(Fintype.card L:ℝ)^2+2*S.card)+128*K)*B := by
    apply (dispersion_le p m M W hd hb hr S ht hC h).trans
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (signal_control p m hd S hS he hv) (by positivity : 0 ≤ 8*C^2))
      (mul_le_mul_of_nonneg_left hdc (by norm_num : (0:ℝ) ≤ 128))).trans_eq
    ring
  have h₂ : radius (errorMap M W ht (pooled p m)) hd b r ^ 2 ≤
      2*(K*B)+2*(1+exp (T*2*b))^2*D := by
    apply (mean_bp_sq p m M W hd hb hr ht hu).trans
    apply add_le_add (mul_le_mul_of_nonneg_left hdc two_pos.le)
    apply mul_le_mul_of_nonneg_right _ hD
    have hb' := hd.trans_le hb
    gcongr
  have hi := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 1+2*(1+exp (T*2*b))^2)
  change D + _ ≤ _
  unfold fluctuationCost
  linarith only [hi,h₂]

end ReplicaMetric
end Visibility
