module
public import Visibility.DiscountCross

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {D v : ℝ}

theorem sign_product (i j : Spin) :
    |Quadrature.sign i * Quadrature.sign j| ≤ 1 := by
  have hi := sign_small i
  have hj := sign_small j
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (Quadrature.sign i + Quadrature.sign j)]
  nlinarith [sq_nonneg (Quadrature.sign i - Quadrature.sign j)]

theorem low_signal (hs : M.Strong) (R : Hidden A) (i j : Spin) :
    1/2 ≤ signal (original hs R).a i j := by
  have hh := mul_le_of_le_one_right (M.amplitude_pos R).le (abs_le.mp (sign_product i j)).2
  rw [signal,original_a]
  linarith [M.amplitude_small R hs]

theorem prior_same (hs : M.Strong) (R : Hidden A) (n : ℕ) (D : ℝ) :
    (M.child (reduceSignal hs D n R)).prior = (M.child (original hs R)).prior := by
  rw [reduceSignal]
  split <;> rfl

theorem signal_gap (hs : M.Strong) (R : Hidden A)
    (hd : M.discount D n ∈ Set.Ioc (0:ℝ) (1/2)) (i j : Spin) :
    |signal (reduceSignal hs D n R).a i j-signal (original hs R).a i j| ≤ M.discount D n := by
  rw [reduceSignal,dite_eq_left hd,signal,signal,original_a]
  change |1-(1-M.discount D n)*M.amplitude R*Quadrature.sign i*Quadrature.sign j -
    (1-M.amplitude R*Quadrature.sign i*Quadrature.sign j)| ≤ _
  rw [show 1-(1-M.discount D n)*M.amplitude R*Quadrature.sign i*Quadrature.sign j -
    (1-M.amplitude R*Quadrature.sign i*Quadrature.sign j) =
    M.discount D n*M.amplitude R*(Quadrature.sign i*Quadrature.sign j) by ring]
  have hh := mul_pos hd.1 (M.amplitude_pos R)
  rw [abs_mul,abs_of_pos hh]
  exact (mul_le_of_le_one_right hh.le (sign_product i j)).trans
    (mul_le_of_le_one_right hd.1.le ((M.amplitude_small R hs).trans (by norm_num)))

theorem local_cost {x y w u N : ℝ} (hn : 0 < N)
    (hx : 1/2 ≤ x) (hg : |y-x| ≤ u) (hw : 0 < w) (hd : w ≤ D^2)
    (hp : x*w/N ≤ 1/2) :
    (y*w/N-x*w/N)^2 / (x*w/N*(1-x*w/N)) ≤ 4*u^2*D^2/N := by
  have h : 0 < x := by linarith
  apply (sparse_cost (s := y) hn h hw hd hp).trans
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  rw [div_le_div_iff₀ (by positivity) hn]
  have hc : 2*(y-x)^2 ≤ 4*u^2*x := by nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg u)]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ D^2*N by positivity)]

end Mother
end Visibility
