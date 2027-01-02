module
public import Visibility.ReplicaGrid

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

def geometricCost (N q : ℕ) (b r : ℝ) (k : ℕ) :=
  ((N+1:ℝ)*(k+1))^q * ((k+1:ℝ)^q)^2 * (((1+2*k)*b)^2/(r^k)^2)

theorem geometric_nonneg (N q : ℕ) (b r : ℝ) (k : ℕ) :
    0 ≤ geometricCost N q b r k := by unfold geometricCost; positivity

set_option maxHeartbeats 700000 in
theorem geometric_sum (N q : ℕ) (hb : 0 < b) (hr : 1 < r) :
    Summable (geometricCost N q b r) := by
  let A := (N+1:ℝ)^q * (2*b)^2 * r^2
  let c := (r^2)⁻¹
  have hc : ‖c‖ < 1 := by
    rw [norm_eq_abs,abs_of_pos (by unfold c; positivity)]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hs := ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(q+q*2+2) * c^n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (q+q*2+2) hc)).mul_left A
  apply Summable.of_nonneg_of_le (geometric_nonneg N q b r) _ hs
  intro k
  unfold geometricCost
  have hh : (1+2*(k:ℝ))*b ≤ (k+1:ℝ)*(2*b) := by linarith
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg (r^k))) (by positivity :
      0 ≤ ((N+1:ℝ)*(k+1))^q*((k+1:ℝ)^q)^2)).trans_eq
  dsimp only [A,c]
  rw [Nat.cast_succ,pow_succ ((r^2)⁻¹),inv_pow,pow_add (_+1) _ 2,pow_add _ q,
    pow_mul _ q,mul_pow (_+1) (_+1) q,mul_pow (_+1) (2*b) 2]
  rw [show (r^2)^k = (r^k)^2 by rw [← pow_mul,mul_comm,pow_mul]]
  field_simp

variable [DecidableEq L] {X : Type*} [Fintype X] (p : FiniteLaw X) (A : X → Dual L)
    {R : ℝ}

theorem mesh_risk (hs : SmallTests p A R) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (N k : ℕ) :
    p.expect (fun x => meshSum (A x) hd b r N k) ≤ geometricCost N (Fintype.card L) b r k * R := by
  have he (i : Index L N k) :
      p.expect (fun x => (sheet (A x) hd (grid d b r i) k/r^k)^2) ≤
        ((k+1:ℝ)^Fintype.card L)^2*(((1+2*k)*b)^2*R)/(r^k)^2 := by
    simp only [div_pow,expect_div]
    exact div_le_div_of_nonneg_right (sheet_risk p A hs hd hb (grid_box hd hb hr i) k) (sq_nonneg _)
  unfold meshSum
  rw [expect_fintype_sum]
  apply (Finset.sum_le_sum fun i _ => he i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,grid_size,geometricCost]
  ring

end ReplicaMetric
end Visibility
