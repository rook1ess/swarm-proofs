module
public import Visibility.GateCharges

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

variable [NeZero n] {O : Type*} [Fintype O] (S : Side L Y) (H : Side L Z)
    (U : Side L O) (hu : ∀ i j, M.kernel i j ≤ b) {z : ℝ}

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)


variable (R : Side L Y) (hn : n*p ∈ Set.Ioo (0:ℝ) 1)

theorem sum_gate_info :
    (∑ i : Fin n, (gate (R.atLabel i) hp).info Q) = n*p*(site R n).info Q := by
  simp only [gate_info,← Finset.mul_sum]
  rw [site,randomMark,mixture_info,expect_uniform,Fintype.card_fin]
  have hx := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  change _ = (n:ℝ)*p*((∑ i : Fin n, (R.atLabel i).info Q)/n)
  field_simp

theorem round_info (h : ∀ Q, |(site R n).info Q| ≤ B) :
    |((gate R hp).column n).info Q - n*p*(site R n).info Q| ≤
      (n:ℝ)^2*(2*p^2*B) := by
  let A := fun i : Fin n => R.atLabel i
  let V := fun i => gate (A i) hp
  have hl := Side.tensor_lower Q V
  have hu := Side.tensor_upper V Q
  have he : (fun P => ∑ i, (V i).info P) =
      fun P => n*p*(site R n).info P := funext fun _ => sum_gate_info _ hp R
  rw [show (∑ i, (V i).info Q) = n*p*(site R n).info Q from sum_gate_info Q hp R] at hl
  rw [he,condition,expect_mul_left] at hu
  change |(Side.tensor V).info Q - _| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  apply (sub_le_sub hu (le_refl (n*p*(site R n).info Q))).trans
  rw [← mul_sub]
  have hh := (le_abs_self _).trans (round_move Q hp (site R n).info h A)
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg n) hp.1.le)).trans_eq (by ring)

theorem copy_test_error (h : ∀ Q, |(site R n).info Q| ≤ B) (U : Side (Labels n L) Z) (k : ℕ) :
    |values Q U ((gate R hp).column n) (site R n).info k -
      values Q U (gate (site R n) hn) (site R n).info k| ≤
      k*((n:ℝ)^2*(2*p^2*B)) := by
  have he := precondition hp R (site R n).info Q hn U h k
  rw [← activated_eq Q U _ hn,
    ← ((Side.Iso.refl U).prod (exchange_copies (gate R hp) n k)).condition_eq] at he
  exact he

end MarkFlow
end Visibility
