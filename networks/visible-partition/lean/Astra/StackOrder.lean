module

public import Astra.Repeated

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Independent observations with a common hidden state. -/
def stack (A : I → Signal X Y) : Signal X (I → Y) where
  base := pi fun i => (A i).base
  lr x v := ∏ i, (A i).lr x (v i)
  pos x v := Finset.prod_pos fun _ _ => (A _).pos _ _
  avg x := by
    rw [expect_pi_product _ (fun i => (A i).lr x)]
    simp [avg]

theorem stack_reindex (A : I → Signal X Y) (e : I ≃ J) (p : FiniteLaw X) :
    (stack A).cost p = (stack (fun j => A (e.symm j))).cost p := by
  apply cost_equiv _ _ _ (Equiv.arrowCongr e (Equiv.refl Y))
  · intro v
    exact (Fintype.prod_equiv e.symm _ (fun i => (A i).base.weight (v i)) fun _ => rfl).symm
  · intro x v
    exact (Fintype.prod_equiv e.symm _ (fun i => (A i).lr x (v i)) fun _ => rfl).symm

theorem stack_succ {n : ℕ} (A : Fin (n+1) → Signal X Y) (p : FiniteLaw X) :
    (stack A).cost p = ((A 0).both (stack (fun i : Fin n => A i.succ))).cost p := by
  symm
  apply cost_equiv _ _ _ (adjoin Y n)
  · intro v
    simp [both,stack,FiniteLaw.bind,pi,adjoin,Fin.prod_univ_succ]
  · intro x v
    simp [both,stack,adjoin,Fin.prod_univ_succ]

theorem stack_fin_le {n : ℕ} (A B : Fin n → Signal X Y)
    (h : ∀ i p, (A i).cost p ≤ (B i).cost p) (p : FiniteLaw X) :
    (stack A).cost p ≤ (stack B).cost p := by
  induction n generalizing p with
  | zero => simp [cost_eq,mix,stack]
  | succ n ih =>
    let C := stack (fun i : Fin n => A i.succ)
    let D := stack (fun i : Fin n => B i.succ)
    rw [stack_succ,stack_succ]
    refine le_trans (b := ((B 0).both C).cost p) ?_ ?_
    · rw [cost_both_comm,cost_both_comm (B 0),cost_both,cost_both]
      exact add_le_add_right (expect_mono _ fun _ => h 0 _) _
    · rw [cost_both,cost_both]
      exact add_le_add_right
        (expect_mono _ fun _ => ih _ _ (fun i => h i.succ) _) _

/-- Output KL order on all priors is preserved under independent products. -/
theorem stack_le (A B : I → Signal X Y) (h : ∀ i p, (A i).cost p ≤ (B i).cost p)
    (p : FiniteLaw X) : (stack A).cost p ≤ (stack B).cost p := by
  rw [stack_reindex A (Fintype.equivFin I),stack_reindex B (Fintype.equivFin I)]
  exact stack_fin_le _ _ (fun _ => h _) p

end Astra.Signal
