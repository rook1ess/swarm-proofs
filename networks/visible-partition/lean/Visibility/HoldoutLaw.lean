module
public import Visibility.Holdout
public import Visibility.Products

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Holdout Astra.Binary
variable {L : Type*} [Fintype L] (M : SBM L) {k m : ℕ} {s t : ℝ}

theorem iid_blocks (x : Labels (k+m) L) : (M.iid (k+m)).weight x =
    (M.iid k).weight (rows k m L x).1 * (M.iid m).weight (rows k m L x).2 := by
  simp only [Model.iid,FiniteLaw.pi,Fin.prod_univ_add,rows_left,rows_right]

def fringe (r : ℝ) (y : Labels m L) :=
  FiniteLaw.pi fun e : Edge m => coin (r * M.kernel (y e.val.1) (y e.val.2))

def panel (s : ℝ) (x : Labels k L) (y : Labels m L) :=
  FiniteLaw.pi fun i => M.fan s (y i) x

theorem channel_blocks (h : t/(↑(k+m:ℕ):ℝ) = s/k) (x : Labels (k+m) L) (g : Graph (k+m)) :
    let y := rows k m L x
    let v := views k m g
    (M.channel t x).weight g = (M.channel s y.1).weight v.1 *
      ((M.panel s y.1 y.2).weight v.2.1 * (M.fringe (s/k) y.2).weight v.2.2) := by
  intro y v
  let f := fun e => (coin (M.rate t x e)).weight (g e)
  change (∏ e, f e) = _
  rw [← (edges k m).prod_comp f,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  have hr (e) : M.rate t x e = s/k * M.kernel (x e.val.1) (x e.val.2) := by
    rw [Model.rate,mul_div_right_comm,h]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    unfold f
    rw [hr]
    change _ = (coin (M.rate s y.1 e)).weight (v.1 e)
    rw [Model.rate,mul_div_right_comm]
    rfl
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    unfold f
    rw [hr,M.symmetric]
    rfl
  · apply Finset.prod_congr rfl
    intro e _
    unfold f
    rw [hr]
    rfl

theorem observe_blocks (h : t/(↑(k+m:ℕ):ℝ) = s/k) (x : Labels (k+m) L)
    (f : Graph k → Fans k m → ℝ) :
    (M.channel t x).expect (fun g => f (views k m g).1 (views k m g).2.1) =
      (M.channel s (rows k m L x).1).expect fun g =>
        (M.panel s (rows k m L x).1 (rows k m L x).2).expect (f g) := by
  rw [expect,← (views k m).symm.sum_comp,Fintype.sum_prod_type,expect]
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_prod_type,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [M.channel_blocks h,(views k m).apply_symm_apply,mul_assoc,← Finset.mul_sum,
    ← Finset.sum_mul,total,one_mul]

def freshLaw (s : ℝ) (x : Labels k L) := M.prior.bind (fun a => M.fan s a x)

def spokes (m : ℕ) (s : ℝ) (x : Labels k L) := FiniteLaw.pi (fun _ : Fin m => M.freshLaw s x)

theorem train_holdout (h : t/(↑(k+m:ℕ):ℝ) = s/k)
    (F : Sample k L → (Fin m → L × Obs (Fin k)) → ℝ) :
    (M.joint (k+m) t).expect (fun z =>
      F ((rows k m L z.1).1,(views k m z.2).1)
        (fun i => ((rows k m L z.1).2 i,(views k m z.2).2.1 i))) =
      (M.joint k s).expect (fun z => (M.spokes m s z.1).expect (F z)) := by
  rw [Model.joint,expect_bind,expect,← (rows k m L).symm.sum_comp,Fintype.sum_prod_type,
    Model.joint,expect_bind,expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [M.iid_blocks,(rows k m L).apply_symm_apply,mul_assoc,← Finset.mul_sum]
  have he (y : Labels m L) := M.observe_blocks h ((rows k m L).symm (x,y))
    (fun g v => F (x,g) (fun i => (y i,v i)))
  simp only [(rows k m L).apply_symm_apply] at he
  simp_rw [he]
  apply congrArg ((M.iid k).weight x * ·)
  change (M.iid m).expect (fun y => (M.channel s x).expect fun g =>
      (M.panel s x y).expect fun v => F (x,g) (fun i => (y i,v i))) = _
  rw [swap_expect]
  exact expect_congr _ fun g => (expect_paired (fun _ : Fin m => M.prior)
    (fun _ a => M.fan s a x) (F (x,g))).symm

end SBM
end Visibility
