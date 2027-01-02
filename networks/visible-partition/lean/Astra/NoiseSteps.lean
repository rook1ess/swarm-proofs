module

public import Astra.LocalBound

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (B : Signal X Y) (p : FiniteLaw X) (R : Signal X Z)

theorem copies_after_zero (F : FiniteLaw X → ℝ) :
    p.after (R.copies 0).send F = F p := by
  have he : p.after (R.copies 0).send F = p.after (empty X).send F := by
    apply after_equiv _ _ _ (Equiv.ofUnique _ _)
    · intro y; simp [copies,pi,empty,uniform]
    · intro x y; simp [copies,empty]
  rw [he,after_empty]

theorem copies_add (j k : ℕ) (F : FiniteLaw X → ℝ) :
    p.after (R.copies (j+k)).send F =
    p.after (R.copies j).send (fun r => r.after (R.copies k).send F) := by
  induction j generalizing p with
  | zero => rw [zero_add,copies_after_zero]
  | succ j ih =>
    rw [Nat.succ_add,copies_after,copies_after]
    exact expect_congr _ fun _ => ih _

theorem future_add (j k : ℕ) :
    B.future p R (j+k) = (B.both (R.copies j)).future p R k := by
  rw [future,future,after_both,after_both,after_both]
  exact expect_congr _ fun _ => copies_add _ _ j k _

theorem future_inc : Monotone (B.future p R) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [future_add,future,future,after_both (B.both _)]
  exact expect_mono _ fun _ => R.cost_mono _ _

theorem future_cost (j : ℕ) :
    (B.both (R.copies (j+1))).cost p =
      (B.both (R.copies j)).cost p + B.future p R j := by
  have he (r : FiniteLaw X) : (R.copies (j+1)).cost r =
      (R.copies j).cost r + r.after (R.copies j).send R.cost := by
    rw [copies_step,← cost_both,← cost_both]
    exact cost_both_comm _ _ _
  rw [cost_both,cost_both,future,after_both]
  simp only [after,he,expect_add,add_assoc]

theorem sum_increments {a : ℕ → ℝ} {h : ℝ}
    (hc : ∀ j, a j ∈ Set.Icc 0 h) (j k m : ℕ) :
    (∑ i ∈ Finset.range m, (a (j+i+k) - a (j+i))) ≤ k*h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : ∑ i ∈ Finset.range m, (a (j+i+(k+1)) - a (j+i+k)) =
        a (j+m+k) - a (j+k) := by
      simpa only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1 k] using
        Finset.sum_range_sub (fun i => a (j+i+k)) m
    have hh := add_le_add he.le ih
    rw [← Finset.sum_add_distrib] at hh
    simp only [sub_add_sub_cancel] at hh
    exact hh.trans (by push_cast; linarith [(hc (j+m+k)).2,(hc (j+k)).1])

theorem smooth_gain {h : ℝ} (hh : 1 ≤ h) (hb : ∀ x y, R.lr x y ≤ h)
    (j k m : ℕ) :
    (∑ i ∈ Finset.range m, ((B.both (R.copies (j+i))).future p R k -
      p.after (B.both (R.copies (j+i))).send R.cost)) ≤ k*(4*h^2) := by
  simp only [← future_add]
  exact sum_increments (B.future_bound p R hh hb) j k m

end Astra.Signal
