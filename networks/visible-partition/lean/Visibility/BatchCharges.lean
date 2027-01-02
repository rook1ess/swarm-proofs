module
public import Visibility.RoundCharges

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

variable (R : Side L Y) (hn : n*p ∈ Set.Ioo (0:ℝ) 1) (G : Side (Labels n L) O)


theorem charge_round_step (h : ∀ Q, |(site R n).info Q| ≤ B) (k : ℕ) :
    |values Q G ((gate R hp).column n) ((gate R hp).column n).info k -
      values Q G (gate (site R n) hn) (gate (site R n) hn).info k| ≤
      (n:ℝ)^2*(2*p^2*B) + n*p*(k*((n:ℝ)^2*(2*p^2*B))) := by
  let A := (gate R hp).column n
  let U := gate (site R n) hn
  let F := (site R n).info
  apply (abs_sub_le _ (n*p*values Q G A F k) _).trans
  apply add_le_add
  · rw [values,values,condition,condition,← expect_mul_left,← expect_sub]
    exact abs_expect_le _ fun _ => round_info _ hp R h
  · have he : values Q G U U.info k = n*p*values Q G U F k := by
      simp only [U,F,values,condition,gate_info,expect_mul_left]
    rw [he,← mul_sub,abs_mul,abs_of_pos hn.1]
    exact mul_le_mul_of_nonneg_left (copy_test_error Q hp R hn h G k) hn.1.le

theorem charge_batch_error (hB : 0 ≤ B) (h : ∀ Q, |(site R n).info Q| ≤ B) (k : ℕ)
    (hk : k*(n*p) ≤ D) :
    |charges Q G ((gate R hp).column n) k - charges Q G (gate (site R n) hn) k| ≤
      k*(1+D)*((n:ℝ)^2*(2*p^2*B)) := by
  let A := (gate R hp).column n
  let U := gate (site R n) hn
  let J := (n:ℝ)^2*(2*p^2*B)
  have hj : 0 ≤ J := by unfold J;positivity
  induction k with
  | zero => simp [first_charge]
  | succ k ih =>
    have hh : (k:ℝ)*(n*p) ≤ D :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hn.1.le).trans hk
    have he : charges Q G A (k+1)-charges Q G U (k+1) =
        (charges Q G A k-charges Q G U k) +
        (values Q G A A.info k-values Q G U U.info k) := by
      rw [← more_charge,← more_charge]
      ring
    rw [he,Nat.cast_succ]
    apply (abs_add_le _ _).trans
    apply (add_le_add (ih hh) (charge_round_step Q hp R hn G h k)).trans
    change ↑k*(1+D)*J + (J + n*p*(k*J)) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hh hj]

theorem price_packet_error (hz : 0 ≤ z) (hB : 0 ≤ B) (h : ∀ Q, |(site R n).info Q| ≤ B) :
    |(G.append ((packet R n z p).column n)).info Q -
      charges Q G (gate (site R n) hp) (slots (n*z) p)| ≤ n*z*p*((1+n*z)*(2*B)) := by
  have hx := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hl := local_probability hp n
  have hr : (n:ℝ)*(p/n) ∈ Set.Ioo (0:ℝ) 1 := by rw [mul_div_cancel₀ _ hx.ne'];exact hp
  have hk := slots_upper (mul_nonneg hx.le hz) hp.1
  have ht : (slots (n*z) p:ℝ)*(n*(p/n)) ≤ n*z := by rw [mul_div_cancel₀ _ hx.ne'];exact hk
  have he := charge_batch_error Q hl R hr G hB h _ ht
  have heq : gate (site R n) hr = gate (site R n) hp := by
    have he' : (n:ℝ)*(p/n) = p := mul_div_cancel₀ _ hx.ne'
    simpa only [lowGate,dite_eq_left hr,dite_eq_left hp] using congrArg (lowGate (site R n)) he'
  rw [heq] at he
  rw [packet,lowGate,dite_eq_left hl,
    ← ((Side.Iso.refl G).prod (exchange_copies (gate R hl) n _)).info_eq]
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk hp.1.le) (by positivity))
  exact le_of_eq (by field_simp)

end MarkFlow
end Visibility
