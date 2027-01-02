module

public import Astra.Matching

@[expose] public section
noncomputable section
namespace Astra
open Equiv FiniteLaw

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable (m : FiniteLaw V) (p : FiniteLaw (V → L))

/-- Conditional pair statistic. -/
def pair (i j : V) := p.expect (fun x => C (x i) (x j))

def energy := m.expect (fun i => m.expect (fun j => pair p i j ^ 2))

theorem energy_nonneg : 0 ≤ energy m p :=
  m.expect_nonneg fun _ => m.expect_nonneg fun _ => sq_nonneg _

theorem overlap_mean (y : V → L) :
    p.expect (fun x => overlap m x y) =
      m.expect (fun i => m.expect (fun j => pair p i j * C (y i) (y j))) := by
  unfold overlap
  rw [p.swap_expect m (fun x i => m.expect (fun j => C (x i) (x j) * C (y i) (y j)))]
  apply m.expect_congr
  intro i
  rw [p.swap_expect m (fun x j => C (x i) (x j) * C (y i) (y j))]
  simp only [pair, expect_mul_right]

/-- Conditional replica identity, with no assumption of coordinate independence. -/
theorem replica_energy :
    p.expect (fun y => p.expect (fun x => overlap m x y)) = energy m p := by
  simp only [overlap_mean]
  rw [p.swap_expect m (fun y i => m.expect (fun j => pair p i j * C (y i) (y j)))]
  apply m.expect_congr
  intro i
  rw [p.swap_expect m (fun y j => pair p i j * C (y i) (y j))]
  simp only [pair, expect_mul_left, sq]

theorem overlap_mean_sq_le (y : V → L) :
    p.expect (fun x => overlap m x y) ^ 2 ≤ energy m p * qreal L ^ 2 := by
  let r := m.bind (fun _ => m)
  let a : V × V → ℝ := fun z => pair p z.1 z.2
  let b : V × V → ℝ := fun z => C (y z.1) (y z.2)
  have hb : r.expect (fun z => b z ^ 2) ≤ qreal L ^ 2 := by
    apply le_trans _ (r.expect_const _).le
    apply r.expect_mono
    intro z
    have : Nonempty L := ⟨y z.1⟩
    have hq : (1 : ℝ) ≤ qreal L := by
      unfold qreal
      exact_mod_cast (Fintype.card_pos (α := L))
    unfold b
    nlinarith [C_min (y z.1) (y z.2), C_max (y z.1) (y z.2)]
  have hr := (r.expect_mul_sq_le a b).trans
    (mul_le_mul_of_nonneg_left hb (r.expect_nonneg fun z => sq_nonneg (a z)))
  rw [overlap_mean]
  simpa only [r, a, b, expect_bind, energy] using hr

variable [Nontrivial L]

theorem qlarge (L : Type*) [Fintype L] [Nontrivial L] : 0 < qreal L - 1 := by
  rw [sub_pos, qreal]
  exact_mod_cast Fintype.one_lt_card

omit [DecidableEq V] in
theorem overlap_le_gain (x y : V → L) :
    overlap m x y ≤ (qreal L - 1) * gain m x y := by
  rw [overlap_eq]
  exact mul_le_mul_of_nonneg_left (mean_score_sq_le_gain m x y) (qlarge L).le

omit [DecidableEq V] in
theorem gain_sq_le_overlap (x y : V → L) :
    gain m x y ^ 2 ≤ (qreal (Perm L) / (qreal L - 1)) * overlap m x y := by
  rw [overlap_eq, ← mul_assoc, div_mul_cancel₀ _ (qlarge L).ne']
  exact gain_sq_le_mean_score_sq m x y

/-- A fixed decision is no better than the fourth-root energy bound. -/
theorem gain_four_le (y : V → L) :
    p.expect (fun x => gain m x y) ^ 4 ≤
      (qreal (Perm L) / (qreal L - 1)) ^ 2 * (energy m p * qreal L ^ 2) := by
  have ht := (p.sq_expect_le_expect_sq (fun x => gain m x y)).trans
    (p.expect_mono (fun x => gain_sq_le_overlap m x y))
  rw [expect_mul_left] at ht
  calc
    _ = (p.expect (fun x => gain m x y) ^ 2) ^ 2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) ht 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (overlap_mean_sq_le m p y) (sq_nonneg _))

/-- A posterior draw yields a linear energy lower bound on expected gain. -/
theorem energy_le_replica_gain :
    energy m p ≤ (qreal L - 1) * p.expect (fun y => p.expect (fun x => gain m x y)) := by
  rw [← replica_energy]
  have h := p.expect_mono fun y => p.expect_mono fun x => overlap_le_gain m x y
  simpa only [expect_mul_left] using h

end Astra
