module
public import Visibility.BatchContraction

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

variable [NeZero n] (H : Side L Y) (G : Eval (Labels n L)) (Q : FiniteLaw (Labels n L))
  (hn : n*p ∈ Set.Ioo (0:ℝ) 1)

theorem site_effect :
    n * excess (site H n) G Q = ∑ i : Fin n, excess (H.atLabel i) G Q := by
  have hx := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [excess,site,randomMark,mixture_condition,expect_uniform,Fintype.card_fin,
    mul_sub,mul_div_cancel₀ _ hx.ne']
  simp only [excess,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem one_round (hG : ∀ Q, |G Q| ≤ B) :
    |condition ((gate H hp).column n).kernel G Q -
      condition (gate (site H n) hn).kernel G Q| ≤ (n:ℝ)^2*(2*p^2*B) := by
  have he := round_error Q hp G hG (fun i : Fin n => H.atLabel i)
  rw [← site_effect] at he
  have hv := gate_excess Q (site H n) hn G
  rw [excess] at hv
  have hx : condition (gate (site H n) hn).kernel G Q =
      G Q + p*(n*excess (site H n) G Q) := by linarith only [hv]
  rw [hx,← sub_sub]
  exact he

theorem match_batch (hG : ∀ Q, |G Q| ≤ B) (k : ℕ) :
    |condition ((copies (gate H hp) k).column n).kernel G Q -
      condition (copies (gate (site H n) hn) k).kernel G Q| ≤ k*((n:ℝ)^2*(2*p^2*B)) := by
  rw [← (exchange_copies _ _ _).condition_eq]
  exact copies_difference Q G _ _ (fun F hF S => one_round hp H F S hn hF) hG k

include hn in
theorem precondition (U : Side (Labels n L) Z) (hG : ∀ Q, |G Q| ≤ B) (k : ℕ) :
    |condition (U.append ((copies (gate H hp) k).column n)).kernel G Q -
      activated Q U (site H n) G (n*p) k| ≤ k*((n:ℝ)^2*(2*p^2*B)) := by
  rw [← activated_eq Q U (site H n) hn,values,program,Side.append_condition,Side.append_condition]
  simp only [condition,← expect_sub]
  exact abs_expect_le _ fun _ => match_batch hp H G _ hn hG k

end MarkFlow
end Visibility
