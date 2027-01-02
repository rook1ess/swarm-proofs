module
public import Visibility.DecisionError

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Pin
variable {X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]
    {n : ℕ} [NeZero n] (W : Fin (n+1) → X → L) {F : Eval X} {B : ℝ}

theorem next_loss (G : Eval X) (P : FiniteLaw X)
    (hg : G P ≤ condition (Pin.reveal (W 0)) G P) :
    Pin.next (uniform (Fin n)) (fun i => W i.succ) G P -
        Pin.next (uniform (Fin (n+1))) W G P ≤
      (Pin.next (uniform (Fin (n+1))) W G P - G P) / n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h := (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mp (first_diff W G P)
  rw [le_div_iff₀ hn]
  linarith

theorem sum_loss (hF : ∀ P, |F P| ≤ B)
    (hi : F ≤ condition (Pin.reveal (W 0)) F)
    (m : ℕ) (P : FiniteLaw X) :
    let A := fun k => steps (uniform (Fin (n+1))) W k F
    let D := fun k => steps (uniform (Fin n)) (fun i => W i.succ) k F
    (∑ k ∈ Finset.range m, (D k P - A k P)) ≤ m * (2*B/n) := by
  intro A D
  let q := uniform (Fin n)
  let V := fun i : Fin n => W i.succ
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    let Δ := fun k Q => D k Q - A k Q
    have h (k : ℕ) : D (k+1) P - A (k+1) P ≤
        Pin.next q V (Δ k) P + (A (k+1) P - A k P)/n := by
      have ha : A k P ≤ condition (Pin.reveal (W 0)) (A k) P := by
        unfold A
        rw [condition_steps]
        exact step_le _ _ hi k P
      have hb := next_loss W (A k) P ha
      have hc : Pin.next q V (Δ k) P = Pin.next q V (D k) P - Pin.next q V (A k) P := by
        simp only [Pin.next,Δ,expect_sub]
      have he : A (k+1) P = Pin.next (uniform (Fin (n+1))) W (A k) P := by unfold A;rw [Pin.succ]
      have hd : D (k+1) P = Pin.next q V (D k) P := by unfold D;rw [Pin.succ]
      rw [he,hd,hc]
      unfold q V
      linarith
    have hi' : (∑ k ∈ Finset.range m, Pin.next q V (Δ k) P) ≤ m * (2*B/n) := by
      have he : (∑ k ∈ Finset.range m, Pin.next q V (Δ k) P) =
          Pin.next q V (fun Q => ∑ k ∈ Finset.range m, Δ k Q) P := by
        simp only [Pin.next,expect_sum]
      rw [he]
      apply le_trans _ (q.expect_const _).le
      apply expect_mono
      intro i
      apply le_trans _ ((marginal P (V i)).expect_const _).le
      exact expect_mono _ fun _ => ih _
    rw [Finset.sum_range_succ']
    have hz : D 0 P - A 0 P = 0 := sub_self (F P)
    rw [hz,add_zero]
    apply (Finset.sum_le_sum fun k _ => h k).trans
    rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_range_sub (fun k => A k P),
      Nat.cast_succ,add_mul,one_mul]
    apply add_le_add hi'
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hu : A m P ≤ B := by
      have hh := step_le (uniform (Fin (n+1))) W (F := F) (G := fun _ => B)
        (fun Q => (abs_le.mp (hF Q)).2) m P
      rwa [step_const] at hh
    have hl : -B ≤ A 0 P := (abs_le.mp (hF P)).1
    linarith

/-- Omitting the new vertex from random disclosure has a cost independent
of the number of disclosures when information only increases value. -/
theorem avoid_uniform (hF : ∀ P, |F P| ≤ B)
    (hi : F ≤ condition (Pin.reveal (W 0)) F)
    {m : ℕ} (hm : 0 < m) (P : FiniteLaw X) :
    randomPins (uniform (Fin n)) (fun i => W i.succ) m F P -
      randomPins (uniform (Fin (n+1))) W m F P ≤ 2*B/n := by
  rw [randomPins,randomPins,← sub_div,← Finset.sum_sub_distrib,
    div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm (2*B/n)]
  exact sum_loss W hF hi m P

end Pin
end Visibility
