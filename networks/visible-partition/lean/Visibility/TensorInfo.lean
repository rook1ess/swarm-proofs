module
public import Visibility.ChannelIso

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin
variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

def tensor (W : Fin n → Side X Y) : Side X (Fin n → Y) where
  kernel x := FiniteLaw.pi (fun i => (W i).kernel x)
  base := FiniteLaw.pi (fun i => (W i).base)
  positive x z := Finset.prod_pos (s := Finset.univ) fun i _ => (W i).positive x (z i)
  full z := Finset.prod_pos (s := Finset.univ) fun i _ => (W i).full (z i)

def split_tensor (W : Fin (n+1) → Side X Y) :
    ((W 0).append (tensor (fun i : Fin n => W i.succ))).Iso (tensor W) where
  e := Fin.consEquiv (fun _ => Y)
  channel x z := by
    change ((W 0).kernel x).weight z.1 * (∏ i : Fin n, ((W i.succ).kernel x).weight (z.2 i)) =
      ∏ i, ((W i).kernel x).weight (Fin.cons (α := fun _ => Y) z.1 z.2 i)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  base z := by
    change (W 0).base.weight z.1 * (∏ i : Fin n, (W i.succ).base.weight (z.2 i)) =
      ∏ i, (W i).base.weight (Fin.cons (α := fun _ => Y) z.1 z.2 i)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem empty_tensor (P : FiniteLaw X) (W : Fin 0 → Side X Y) : (tensor W).info P = 0 := by
  have h : P.output (tensor W).kernel = (tensor W).base := by
    apply weights_ext
    intro y
    change P.expect (fun x => ∏ i, ((W i).kernel x).weight (y i)) = ∏ i, (W i).base.weight (y i)
    simp
  rw [info,price,h,KL]
  have hp := (tensor W).full
  simp only [div_self (hp _).ne',Real.log_one,expect_const]

theorem tensor_lower (P : FiniteLaw X) (W : Fin n → Side X Y) :
    (∑ i, (W i).info P) ≤ (tensor W).info P := by
  induction n with
  | zero => rw [empty_tensor]; simp
  | succ n ih =>
    let T := tensor (fun i : Fin n => W i.succ)
    rw [← (split_tensor W).info_eq,append_info,Fin.sum_univ_succ]
    exact add_le_add le_rfl ((ih _).trans (T.info_mono P (W 0).kernel))

theorem tensor_upper (W : Fin n → Side X Y) (P : FiniteLaw X) :
    (tensor W).info P ≤ condition (tensor W).kernel (fun Q => ∑ i, (W i).info Q) P := by
  induction n generalizing P with
  | zero => rw [empty_tensor]; simp [condition]
  | succ n ih =>
    let T := tensor (fun i : Fin n => W i.succ)
    rw [← (split_tensor W).info_eq,← (split_tensor W).condition_eq,
      append_info,append_condition]
    simp only [Fin.sum_univ_succ,condition,expect_add]
    apply add_le_add
    · apply ((W 0).info_mono P (W 0).kernel).trans
      exact expect_mono _ fun y => (W 0).info_mono _ T.kernel
    · exact expect_mono _ fun y => ih _ _

end Side
end Visibility
