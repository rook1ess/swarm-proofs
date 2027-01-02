module
public import Visibility.SpinAverage
public import Visibility.DegreeMean

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
variable {X : Type*} [Fintype X] {r s : X → ℝ} {m : ℕ} {a b c : ℝ}

def overlap (d : X → ℕ) (r s : X → ℝ) :=
  ∑ i, (d i:ℝ)*((d i-1:ℕ)*(r i*s i))

def baseEnergy (a b u x y : ℝ) := 2*b*y^2 + (2*a*x^2+u^2)

theorem energy_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (u x y z : ℝ) (l : ℕ) (r s : ℝ) :
    energy u (Real.sqrt a*x) (Real.sqrt b*y) (Real.sqrt a*Real.sqrt b*z) l r s =
      baseEnergy a b u x y + (l-1:ℕ)*(r*s)*(a*b*z^2) := by
  simp only [energy,baseEnergy,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

theorem energy_total {d : X → ℕ} (hd : ∑ i, d i = 2*m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a*b*overlap d r s ≤ 2*m*c) (u x y z : ℝ) :
    ∑ i, (d i:ℝ)*energy u (Real.sqrt a*x) (Real.sqrt b*y)
      (Real.sqrt a*Real.sqrt b*z) (d i) (r i) (s i) ≤
      2*m*(c*z^2+baseEnergy a b u x y) := by
  have hd' : ∑ i, (d i:ℝ) = 2*(m:ℝ) := by exact_mod_cast hd
  simp only [energy_eq ha hb,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hd']
  have hx : ∑ i, (d i:ℝ)*((d i-1:ℕ)*(r i*s i)*(a*b*z^2)) =
      overlap d r s * (a*b*z^2) := by
    rw [overlap,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg z)]

theorem product_energy {d : X → ℕ} (hm : 0 < m) (hd : ∑ i, d i = 2*m)
    (hr : ∀ i, active (r i)) (hs : ∀ i, active (s i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a*b*overlap d r s ≤ 2*m*c)
    (u x y z : ℝ) :
    (∏ i, Real.sqrt (energy u (Real.sqrt a*x) (Real.sqrt b*y)
      (Real.sqrt a*Real.sqrt b*z) (d i) (r i) (s i)) ^ d i) ≤
      (c*z^2+baseEnergy a b u x y)^m := by
  apply weighted_root hm hd (by unfold baseEnergy; positivity) _ (energy_total hd ha hb he u x y z)
  intro i
  exact le_trans (by positivity) (energy_low (hr i) (hs i) _ _ _ _ _)

end Quadrature
end Visibility
