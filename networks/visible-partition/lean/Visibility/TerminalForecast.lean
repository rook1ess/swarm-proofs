module
public import Visibility.BatchNoise

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

theorem terminal_score (Q : FiniteLaw X) (k : ℕ) (z : Fin k → Y) :
    (copies W k).score P z - k*W.info Q ≤ Q.expect (fun x => innovations W x k P z) := by
  induction k generalizing P with
  | zero => simp [empty_score,innovations]
  | succ k ih =>
    obtain ⟨⟨y,w⟩,rfl⟩ := (Fin.consEquiv (n := k) (fun _ => Y)).surjective z
    change (copies W (k+1)).score P (Fin.cons (α := fun _ => Y) y w) - _ ≤
      Q.expect (fun x => innovations W x (k+1) P (Fin.cons (α := fun _ => Y) y w))
    simp only [copies_score,innovations_cons,fluctuation,expect_add,expect_sub,expect_const,
      Nat.cast_succ]
    linarith only [forecast_bound P W Q,ih (P.posterior W.kernel y) w]

def finalError (k : ℕ) (z : Fin k → Y) :=
  (P.posterior (copies W k).kernel z).expect (fun x => innovations W x k P z)

theorem final_square (h : ∀ x y, |W.direct x y| ≤ B) (k : ℕ) :
    (P.output (copies W k).kernel).expect (fun z => finalError P W k z ^ 2) ≤ k*B^2 := by
  apply (expect_mono _ fun z => sq_expect_le_expect_sq (P.posterior (copies W k).kernel z)
    (fun x => innovations W x k P z)).trans
  rw [P.disintegrate (copies W k).kernel (fun x z => innovations W x k P z ^ 2)]
  exact (P.expect_mono fun x => innovations_square P W h x k).trans_eq (P.expect_const _)

theorem initial_score (k : ℕ) :
    k*W.info P ≤ (copies W k).info P := by
  apply le_trans _ (Side.tensor_lower P (fun _ : Fin k => W))
  simp

end MarkFlow
end Visibility
