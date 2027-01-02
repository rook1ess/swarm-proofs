module
public import Visibility.ExtendPins

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {I X L : Type*} [Fintype I] [Fintype X] [Fintype L] [DecidableEq L]
    (p : FiniteLaw I) (V : I → X → L) {F G : Eval X} {B : ℝ}

theorem steps_diff (h : ∀ Q, |F Q-G Q| ≤ B) (k : ℕ) (P : FiniteLaw X) :
    |steps p V k F P - steps p V k G P| ≤ B := by
  have hl := step_le p V (F := fun _ => -B) (G := fun Q => F Q-G Q)
    (fun Q => (abs_le.mp (h Q)).1) k P
  have hu := step_le p V (G := fun _ => B) (F := fun Q => F Q-G Q)
    (fun Q => (abs_le.mp (h Q)).2) k P
  rw [step_sub,step_const] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

theorem next_diff (h : ∀ Q, |F Q-G Q| ≤ B) (P : FiniteLaw X) :
    |Pin.next p V F P - Pin.next p V G P| ≤ B := steps_diff p V h 1 P

variable {n : ℕ} [NeZero n] (W : Fin (n+1) → X → L)

theorem first_diff (H : Eval X) (P : FiniteLaw X) :
    Pin.next (uniform (Fin (n+1))) W H P -
        Pin.next (uniform (Fin n)) (fun i => W i.succ) H P =
      (condition (Pin.reveal (W 0)) H P -
        Pin.next (uniform (Fin n)) (fun i => W i.succ) H P) / (n+1) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let f := fun i => condition (Pin.reveal (W i)) H P
  change (uniform (Fin (n+1))).expect f - (uniform (Fin n)).expect (fun i => f i.succ) =
    (f 0 - (uniform (Fin n)).expect (fun i => f i.succ))/(n+1)
  simp only [expect_uniform,Fintype.card_fin,Nat.cast_succ]
  rw [Fin.sum_univ_succ]
  field_simp
  ring

theorem avoid_steps
    (h : ∀ Q, |condition (Pin.reveal (W 0)) F Q -
        Pin.next (uniform (Fin n)) (fun i => W i.succ) F Q| ≤ B)
    (k : ℕ) (P : FiniteLaw X) :
    |steps (uniform (Fin (n+1))) W k F P -
      steps (uniform (Fin n)) (fun i => W i.succ) k F P| ≤ k*(B/(n+1)) := by
  let q := uniform (Fin n)
  let V := fun i : Fin n => W i.succ
  induction k generalizing P with
  | zero => simp [steps]
  | succ k ih =>
    rw [Pin.succ,Pin.succ,Nat.cast_succ,add_mul,one_mul]
    apply (abs_sub_le _ (Pin.next (uniform (Fin (n+1))) W (steps q V k F) P) _).trans
    refine add_le_add (next_diff _ _ ih _) ?_
    rw [first_diff W (steps q V k F) P,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [condition_steps,← Pin.succ,Pin.last]
    exact steps_diff q V h k P

theorem avoid_pins
    (h : ∀ Q, |condition (Pin.reveal (W 0)) F Q -
        Pin.next (uniform (Fin n)) (fun i => W i.succ) F Q| ≤ B)
    (hB : 0 ≤ B) {m : ℕ} (hm : 0 < m) (P : FiniteLaw X) :
    |randomPins (uniform (Fin (n+1))) W m F P -
      randomPins (uniform (Fin n)) (fun i => W i.succ) m F P| ≤ m*B/(n+1) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [randomPins,randomPins,← sub_div,abs_div,abs_of_pos hm',div_le_iff₀ hm',
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have he (k) (hk : k ∈ Finset.range m) :=
    (avoid_steps W h k P).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (Finset.mem_range.mp hk).le) (by positivity))
  apply (Finset.sum_le_sum he).trans_eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end Pin
end Visibility
