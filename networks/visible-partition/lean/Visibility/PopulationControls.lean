module
public import Visibility.CenterDispersion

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

def readoutVariance (g : L → ℝ) :=
  p.expect fun i => (readout (m i) g-readout (pooled p m) g)^2

def varianceSum := ∑ g ∈ S, readoutVariance p m g

theorem varianceSum_nonneg : 0 ≤ varianceSum p m S :=
  Finset.sum_nonneg fun _ _ => expect_nonneg _ fun _ => sq_nonneg _

theorem readout_spread (hg : Box d b g) : spread p m (entropyTest hd g) = readoutVariance p m g := by
  unfold spread readoutVariance
  simp only [gap,sub_apply,readout_apply hd hg]

theorem signal_control (hS : ∀ g ∈ S, Box d b g)
    {B : ℝ} (he : ∀ a, spread p m (position a) ≤ 4*B)
    (hv : varianceSum p m S ≤ B) :
    signalsVariance p m hd S ≤ (8*(Fintype.card L:ℝ)^2 + 2*S.card)*B := by
  have h₁ : ∑ a, spread p m (position a) ≤ Fintype.card L*(4*B) :=
    (Finset.sum_le_sum (s := Finset.univ) fun a _ => he a).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  have h₂ : ∑ g ∈ S, spread p m (entropyTest hd g) = varianceSum p m S :=
    Finset.sum_congr rfl fun g hg => readout_spread p m hd (hS g hg)
  rw [signalsVariance,h₂]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 2*(Fintype.card L:ℝ))) (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 2*(S.card:ℝ)))).trans_eq (by ring)

include hb hr in
theorem mean_bp_sq (hu : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    radius (errorMap M W ht (pooled p m)) hd b r ^ 2 ≤
      2*defectCost p m M W hd ht b r +
      2*(1+exp (t*2*b))^2*dispersion p m hd b r := by
  have h := pow_le_pow_left₀ (radius_nonneg _ hd hb hr)
    (pooled_equation p m M W hd hb hr ht hu) 2
  let F := fun i => radius (errorMap M W ht (m i)) hd b r
  let G := fun i => radius (gap (m i) (pooled p m)) hd b r
  let c := 1+exp (t*2*b)
  apply h.trans
  have he : (p.expect F+c*p.expect G)^2 ≤ 2*(p.expect F)^2+2*c^2*(p.expect G)^2 := by
    linarith only [sq_nonneg (p.expect F-c*p.expect G)]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (p.sq_expect_le_expect_sq F) two_pos.le)
    (mul_le_mul_of_nonneg_left (p.sq_expect_le_expect_sq G) (by positivity)))

def fluctuationCost (T b C K : ℝ) (q m : ℕ) :=
  (1+2*(1+exp (T*2*b))^2)*(8*C^2*(8*(q:ℝ)^2 + 2*m) + 128*K) + 2*K

end ReplicaMetric
end Visibility
