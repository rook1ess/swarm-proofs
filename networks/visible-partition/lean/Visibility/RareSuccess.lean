module
public import Visibility.MarkTest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoisyBit
open Pin Real

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y] {n : ℕ}
  {α β u p t ε B : ℝ} {f : L → ℝ}

variable (M : SBM L) {r K C : ℝ}

theorem on_success (ha : Allowed α f) (hβ : |β| ≤ 1/2)
    (hp : 0 < β*α) (hr : 0 < r)
    (hcost : averageScore M (test ha) t n ≤ r)
    (hgain : 2*r ≤ β*α*(n*ε)-2*n*β^2)
    (hn : 0 < (n:ℝ)) (x : Score n) (z : Sample n L) :
    r/2 * hit (fun w => ε < correlation f x w) z ≤
      (((test ha).column n).kernel z.1).expect (loss M ha t r β x z) := by
  let P := ((test ha).column n).kernel z.1
  let R := loss M ha t r β x z
  have hu (y : Bits n) := penalty_lower hr hcost (score M (test ha) t n z.2 y)
    (stake β x z.2 y) (stake (-β) x z.2 y)
  have h₁ : P.expect (stake β x z.2) ≤ P.expect R + 3*r/2 :=
    (expect_mono P fun y => (hu y).1).trans_eq (by rw [expect_add,expect_const];rfl)
  have h₂ : P.expect (stake (-β) x z.2) ≤ P.expect R + 3*r/2 :=
    (expect_mono P fun y => (hu y).2).trans_eq (by rw [expect_add,expect_const];rfl)
  by_cases hs : ε < correlation f x z
  · simp only [hit,hs,↓reduceIte,mul_one]
    rw [correlation,abs_div,abs_of_pos hn,lt_div_iff₀ hn,mul_comm ε] at hs
    have hh := hgain.trans (sub_le_sub (mul_le_mul_of_nonneg_left hs.le hp.le) le_rfl)
    rcases le_total 0 (signedSum f x z) with hl | hl
    · rw [abs_of_nonneg hl] at hh
      have hc := (stake_floor ha hβ x z).trans h₁
      change _ ≤ P.expect R
      linarith
    · rw [abs_of_nonpos hl] at hh
      have hc := (stake_floor ha (show |-β| ≤ 1/2 by rwa [abs_neg]) x z).trans h₂
      change _ ≤ P.expect R
      linarith
  · simp only [hit,hs,↓reduceIte,mul_zero]
    exact expect_nonneg _ fun y => penalty_pos hr _ _ _ _

theorem win_bound (ha : Allowed α f) (hβ : |β| ≤ 1/2)
    (hp : 0 < β*α) (hK : 0 < K)
    (hcost : averageScore M (test ha) t n ≤ n*K)
    (hgain : 2*K ≤ β*α*ε - 2*β^2)
    (hvar : (joint M (test ha) t n).expect (fun z =>
      (score M (test ha) t n z.1.2 z.2 - averageScore M (test ha) t n)^2) ≤ n*C)
    (hn : 0 < (n:ℝ)) (x : Score n) :
    n * M.wins t f ε x ≤ 2*(2+C/(2*K))/K := by
  have he : 2*(n*K) ≤ β*α*(n*ε)-2*n*β^2 := by nlinarith [mul_le_mul_of_nonneg_left hgain hn.le]
  have hh := expect_mono (M.joint n t) (on_success M ha hβ hp (mul_pos hn hK) hcost he hn x)
  rw [expect_mul_left] at hh
  have hl := loss_mean M ha t (n*K) hβ x
  dsimp only at hl
  rw [joint,expect_bind] at hl
  have hb : n*K/2 * M.wins t f ε x ≤ 2+C/(2*K) := by
    apply hh.trans
    apply hl.le.trans
    refine add_le_add le_rfl ?_
    exact (div_le_div_of_nonneg_right hvar (show 0 ≤ 2*(n*K) by positivity)).trans_eq (by field_simp)
  rw [le_div_iff₀ hK]
  linarith

end NoisyBit
end Visibility
