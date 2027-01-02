module
public import Visibility.BatchScore

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

def fluctuation (x : X) (y : Y) := W.score P y - forecast P W x

def innovations (W : Side X Y) (x : X) : (k : ℕ) → FiniteLaw X → (Fin k → Y) → ℝ
  | 0, _, _ => 0
  | k+1, Q, z => fluctuation Q W x (z 0) +
      innovations W x k (Q.posterior W.kernel (z 0)) (fun i => z i.succ)

theorem centered_step (x : X) :
    (W.kernel x).expect (fluctuation P W x) = 0 := by
  change (W.kernel x).expect (fun y => W.score P y - (W.kernel x).expect (W.score P)) = 0
  rw [expect_sub,expect_const,sub_self]

theorem fluctuation_bound (h : ∀ x y, |W.direct x y| ≤ B) (x : X) :
    (W.kernel x).expect (fun y => fluctuation P W x y ^ 2) ≤ B^2 := by
  have hh := covariance_le (W.kernel x) (W.score P) 0
  rw [covariance_centered] at hh
  simp only [← sq,sub_zero] at hh
  apply hh.trans
  apply le_trans _ ((W.kernel x).expect_const _).le
  exact expect_mono _ fun y => by
    rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (score_bounded P W h y) _

theorem innovations_cons (x : X) (y : Y) (z : Fin k → Y) :
    innovations W x (k+1) P (Fin.cons (α := fun _ => Y) y z) =
      fluctuation P W x y + innovations W x k (P.posterior W.kernel y) z := by
  simp only [innovations,Fin.cons_zero,Fin.cons_succ]

theorem innovations_mean (x : X) (k : ℕ) :
    (pi fun _ : Fin k => W.kernel x).expect (innovations W x k P) = 0 := by
  induction k generalizing P with
  | zero => simp [innovations]
  | succ k ih =>
    rw [expect_cons,swap_expect]
    simp only [innovations_cons,expect_add,expect_const,ih,add_zero,centered_step]

theorem innovations_square (h : ∀ x y, |W.direct x y| ≤ B) (x : X) (k : ℕ) :
    (pi fun _ : Fin k => W.kernel x).expect (fun z => innovations W x k P z ^ 2) ≤ k*B^2 := by
  induction k generalizing P with
  | zero => simp [innovations]
  | succ k ih =>
    rw [expect_cons,swap_expect]
    simp only [innovations_cons,add_sq,expect_add,expect_const,expect_mul_left,
      innovations_mean,mul_zero,add_zero]
    apply (add_le_add (fluctuation_bound P W h x)
      ((expect_mono (W.kernel x) fun y => ih (P.posterior W.kernel y)).trans_eq
        ((W.kernel x).expect_const _))).trans_eq
    push_cast
    ring

end MarkFlow
end Visibility
