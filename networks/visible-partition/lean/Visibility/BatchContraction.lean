module
public import Visibility.GateRound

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

variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval X) (h : ∀ Q, |F Q| ≤ B)

theorem copies_condition (k : ℕ) :
    condition (copies W (k+1)).kernel F P =
      condition W.kernel (condition (copies W k).kernel F) P := by
  rw [← (split_copies W k).condition_eq,Side.append_condition]

theorem copies_difference (W : Side X Y) (V : Side X Z)
    (he : ∀ G : Eval X, (∀ Q, |G Q| ≤ B) → ∀ Q,
      |condition W.kernel G Q - condition V.kernel G Q| ≤ C)
    (hF : ∀ Q, |F Q| ≤ B) (k : ℕ) :
    |condition (copies W k).kernel F P - condition (copies V k).kernel F P| ≤ k*C := by
  induction k generalizing P with
  | zero => simp [copies,empty_column]
  | succ k ih =>
    rw [copies_condition,copies_condition,Nat.cast_succ,add_mul,one_mul]
    apply (abs_sub_le _ (condition W.kernel (condition (copies V k).kernel F) P) _).trans
    apply add_le_add _ (he _ (fun Q => abs_expect_le _ fun _ => hF _) P)
    simp only [condition,← expect_sub]
    exact abs_expect_le _ fun _ => ih _

def matrixFlip (n k : ℕ) (Y : Type*) :
    (Fin k → Fin n → Y) ≃ (Fin n → Fin k → Y) where
  toFun y i j := y j i
  invFun y j i := y i j
  left_inv _ := rfl
  right_inv _ := rfl

def exchange_copies (H : Side L Y) (n k : ℕ) :
    (copies (H.column n) k).Iso ((copies H k).column n) where
  e := matrixFlip n k Y
  channel x y := Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => (H.kernel (x i)).weight (y j i))
  base y := Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => H.base.weight (y j i))

end MarkFlow
end Visibility
