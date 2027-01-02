module
public import Visibility.AddVertex

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Grow Pin GraphKL Astra.Binary
namespace SBM
variable {L : Type*} [Fintype L] {n : ℕ} (M : SBM L)

theorem channel_split (hn : 0 < (n:ℝ)) (t : ℝ) (a : L) (x : Labels n L) (g : Graph (n+1)) :
    (M.channel t (Grow.cons a x)).weight g =
      (M.channel (oldDensity n t) x).weight (split n g).1 *
      (M.fan (oldDensity n t) a x).weight (split n g).2 := by
  change (∏ e, (coin (M.rate t (Grow.cons a x) e)).weight (g e)) = _
  rw [prod_edges]
  congr 1
  · change _ = ∏ e, (coin (M.rate (oldDensity n t) x e)).weight ((split n g).1 e)
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Model.rate,Model.rate,split_old]
    simp only [old,cons_succ]
    rw [mul_div_right_comm, mul_div_right_comm (oldDensity n t),old_rate hn]
  · change _ = ∏ i, (coin (oldDensity n t/n*M.kernel a (x i))).weight ((split n g).2 i)
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Model.rate,split_new,old_rate hn]
    simp only [fresh,cons_succ,cons_zero,mul_div_right_comm]

theorem reference_split (hn : 0 < (n:ℝ)) (t : ℝ) (g : Graph (n+1)) :
    (reference (Edge (n+1)) (t/((n+1:ℕ):ℝ))).weight g =
    (reference (Edge n) (oldDensity n t/n)).weight (split n g).1 *
    (reference (Fin n) (oldDensity n t/n)).weight (split n g).2 := by
  rw [old_rate hn]
  exact prod_edges (fun e => (coin (t/((n+1:ℕ):ℝ)*1)).weight (g e))

def extend (P : FiniteLaw (Labels n L)) : FiniteLaw (Labels (n+1) L) where
  weight x := M.prior.weight (x 0) * P.weight (fun i => x i.succ)
  nonneg x := mul_nonneg (M.prior.nonneg _) (P.nonneg _)
  total := by
    rw [← (Fin.consEquiv (n := n) (fun _ => L)).sum_comp,Fintype.sum_prod_type]
    simp [Fin.consEquiv,← Finset.mul_sum,P.total,M.prior.total]

theorem extend_cons (P : FiniteLaw (Labels n L)) (a : L) (x : Labels n L) :
    (M.extend P).weight (Grow.cons a x) = M.prior.weight a * P.weight x := by
  simp [extend,cons_succ,cons_zero]

theorem extend_iid (n : ℕ) : M.extend (M.iid n) = M.iid (n+1) := by
  apply weights_ext
  intro x
  exact (Fin.prod_univ_succ (fun i => M.prior.weight (x i))).symm

theorem extend_eval (P : FiniteLaw (Labels n L)) (f : Labels (n+1) L → ℝ) :
    (M.extend P).expect f = M.prior.expect fun a => P.expect fun x => f (Grow.cons a x) := by
  rw [expect,← (Fin.consEquiv (n := n) (fun _ => L)).sum_comp,Fintype.sum_prod_type,expect]
  apply Finset.sum_congr rfl
  intro a _
  rw [expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (M.extend P).weight (Grow.cons a x) * _ = _
  rw [extend_cons,mul_assoc]
  rfl

end SBM
end Visibility
