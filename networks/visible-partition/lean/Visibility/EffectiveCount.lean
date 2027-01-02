module
public import Visibility.GatedHistory

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)

theorem gate_normalization {k L n p : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hn : 0 ≤ n) (hc : 0 ≤ C) (hd : 0 ≤ D) (hl : 0 ≤ L) (B : ℝ) :
    3*(p*L)^2 + (2*k*(p*B^2)+3*D*(k*(p*B^2)+C*n/p*(p*L)))/k^2 ≤
      p^2 * (incrementConstant B C D*(L^2+(k*p+n*L)/(k*p)^2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (scaled_bound (mul_pos hk hp) hn hc hd hl B)
    (sq_nonneg p))
  rw [show C*n/p*(p*L) = C*n*L by field_simp,mul_add (p^2),mul_pow p L]
  have he (x : ℝ) : p^2*(x/(k*p)^2) = x/k^2 := by field_simp
  rw [he,← mul_assoc (p^2) 3,mul_comm (p^2) 3,mul_assoc (3:ℝ) (p^2)]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [show 0 ≤ D*k*p*B^2 by positivity]

theorem gate_variance (hk : 0 < k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : Budget W (gate V hp) (C*n/p))
    (g : Budget (later W (gate V hp) k) (gate V hp) (C*n/p))
    (hv : VarianceBound P (later W (gate V hp) k) D)
    (gv : VarianceBound P (later (later W (gate V hp) k) (gate V hp) k) D)
    (hb : ∀ x y, |V.direct x y| ≤ B) :
    let L₀ := trialGap P W V (gate V hp) k
    signalVariance P (later W (gate V hp) k) V ≤
      incrementConstant B C D*(L₀^2+(k*p+n*L₀)/(k*p)^2) := by
  have he := risk_variance P W (gate V hp) hk
    (div_nonneg (mul_nonneg hc (Nat.cast_nonneg n)) hp.1.le) hd h g hv gv (gate_risk V hp hb)
  have hl := variation_pos P W (gate V hp) k
  rw [signal_gate,variation_gate] at he
  rw [variation_gate] at hl
  exact le_of_mul_le_mul_left (he.trans (gate_normalization hp.1 (Nat.cast_pos.mpr hk)
    (Nat.cast_nonneg n) hc hd (nonneg_of_mul_nonneg_right hl hp.1) _))
      (sq_pos_of_pos hp.1)

end MarkFlow
end Visibility
