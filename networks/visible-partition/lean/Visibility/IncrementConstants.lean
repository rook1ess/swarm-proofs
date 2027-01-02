module
public import Visibility.GraphBudget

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

open Astra.Binary SBM
variable {d b t : ℝ} (M : SBM L) (A : Side (Labels n L) Y) (Q : FiniteLaw (Labels n L))
  (hd : 0 < d) (sm : Small (t/n) b) (hw : ∀ a c, M.kernel a c ∈ Set.Icc d b)

theorem variation_pos (k : ℕ) : 0 ≤ variation P W V k :=
  sub_nonneg.mpr ((mean_rises P W V k).trans (mean_rises P (later W V k) V k))

def incrementConstant (B C D : ℝ) := 3+(2*B^2+3*D*(2*B)^2)+3*D*C

theorem scaled_bound {x n k : ℝ} (hk : 0 < k) (hn : 0 ≤ n)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hx : 0 ≤ x) (B : ℝ) :
    3*x^2 + (2*k*B^2 + 3*(D*(k*(2*B)^2+(C*n)*x)))/k^2 ≤
    incrementConstant B C D*(x^2+(k+n*x)/k^2) := by
  let K := incrementConstant B C D
  have h₁ : 3 ≤ K := by
    dsimp only [K,incrementConstant];exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have h₂ : 2*B^2+3*D*(2*B)^2 ≤ K := by
    dsimp only [K,incrementConstant];exact le_trans (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right (by positivity))
  have h₃ : 3*D*C ≤ K := le_add_of_nonneg_left (by positivity)
  rw [mul_add (incrementConstant _ _ _),← mul_div_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change _ ≤ K*_
  linarith only [mul_le_mul_of_nonneg_right h₂ hk.le,
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg hn hx)]

theorem budget_scaled (hk : 0 < k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : Budget W V (C*n)) (g : Budget (later W V k) V (C*n))
    (hv : VarianceBound P (later W V k) D)
    (gv : VarianceBound P (later (later W V k) V k) D)
    (hb : ∀ x y, |V.direct x y| ≤ B) :
    signalVariance P (later W V k) V ≤
      incrementConstant B C D*(variation P W V k ^ 2 +
        (k+n*variation P W V k)/(k:ℝ)^2) :=
  (budget_variance P W V hk (by positivity) hd h g hv gv hb).trans
    (scaled_bound (Nat.cast_pos.mpr hk) (Nat.cast_nonneg n) hc hd (variation_pos _ _ _ _) _)

theorem budget_layers {m : ℕ} {U T : ℝ} (hu : 0 ≤ U) (hD : 0 ≤ D)
    (hg : Budget W V (T*n)) (hs : Budget V V D) (hm : (m:ℝ) ≤ U*n) (hk : k ≤ U*(n:ℝ)) :
    let F := later W V m
    let A := (T+2*U*D)*n
    Budget F V A ∧ Budget (later F V k) V A := by
  have h := Budget.append V hg (Budget.repeat V hs m)
  have h' := Budget.append V h (Budget.repeat V hs k)
  have hh := mul_le_mul_of_nonneg_right hm hD
  have hl := mul_le_mul_of_nonneg_right hk hD
  have hz : 0 ≤ U*n*D := by positivity
  exact ⟨Budget.weaken V h (by linarith only [hh,hz]),
    Budget.weaken V h' (by linarith only [hh,hl])⟩

end MarkFlow
end Visibility
