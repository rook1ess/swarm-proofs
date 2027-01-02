module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Visibility.ProductDiff

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Matrix
variable {L : Type*} [Fintype L] [DecidableEq L] (K : Matrix L L ℝ) {m : ℕ}

def walk (a b : L) (x : Fin m → L) :=
  ∏ j : Fin (m+1), K (Fin.cons (α := fun _ => L) a x j) (Fin.snoc (α := fun _ => L) x b j)

omit [Fintype L] [DecidableEq L] in
theorem walk_cons (a b c : L) (x : Fin m → L) :
    walk K a b (Fin.cons (α := fun _ => L) c x) = K a c * walk K c b x := by
  unfold walk
  rw [← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem walk_power (a b : L) (m : ℕ) :
    (K^(m+1)) a b = ∑ x : Fin m → L, walk K a b x := by
  induction m generalizing a with
  | zero =>
    rw [pow_one,Fintype.sum_unique,walk,Fin.prod_univ_one]
    have he : (0 : Fin 1) = Fin.last 0 := rfl
    rw [Fin.cons_zero,he,Fin.snoc_last]
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply,← (Fin.consEquiv (n := m) (fun _ => L)).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (walk_cons K a b c x).symm

omit [Fintype L] [DecidableEq L] in
theorem cyclic_shift (a : L) (x : Fin m → L) (j : Fin (m+1)) :
    (Fin.cons (α := fun _ => L) a x : Fin (m+1) → L) (j+1) = Fin.snoc (α := fun _ => L) x a j := by
  induction j using Fin.lastCases with
  | last => rw [Fin.last_add_one,Fin.cons_zero,Fin.snoc_last]
  | cast j =>
    have he : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      rw [Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last j)]
      rfl
    rw [he,Fin.cons_succ,Fin.snoc_castSucc]

theorem trace_walk (m : ℕ) :
    (K^(m+1)).trace = ∑ x : Fin (m+1) → L, ∏ j, K (x j) (x (j+1)) := by
  rw [Matrix.trace,← (Fin.consEquiv (n := m) (fun _ => L)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply,walk_power]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun j _ => by
    change K _ _ = K (Fin.cons (α := fun _ => L) a x j) (Fin.cons (α := fun _ => L) a x (j+1))
    rw [cyclic_shift]

end Weighted
end Visibility
