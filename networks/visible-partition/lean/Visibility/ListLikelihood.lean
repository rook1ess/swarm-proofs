module
public import Visibility.Vacuum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Real Astra.Binary Function
namespace Star
variable {n k : ℕ}

def duplicate (z : Fin k → Fin n) := ¬ Injective z

theorem duplicate_prob (n k : ℕ) [NeZero n] :
    prob (FiniteLaw.pi (fun _ : Fin k => uniform (Fin n))) duplicate ≤ (k:ℝ)^2/n := by
  classical
  let P := FiniteLaw.pi (fun _ : Fin k => uniform (Fin n))
  let C := fun i j : Fin k => fun z : Fin k → Fin n =>
    if i = j then (0:ℝ) else if z i = z j then 1 else 0
  have h (z : Fin k → Fin n) : hit duplicate z ≤ ∑ i, ∑ j, C i j z := by
    have hp (i j) : 0 ≤ C i j z := by unfold C;split <;> first | exact le_rfl | split <;> simp
    unfold hit
    split
    · rename_i he
      unfold duplicate Injective at he
      push Not at he
      obtain ⟨i,j,he,hne⟩ := he
      have h₁ : C i j z = 1 := by simp [C,hne,he]
      exact h₁.symm.le.trans ((Finset.single_le_sum (s := Finset.univ)
        (f := fun j => C i j z) (fun j _ => hp _ _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, C i j z)
          (fun i _ => Finset.sum_nonneg fun j _ => hp i j) (Finset.mem_univ i)))
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hp _ _
  have hb (i j) : P.expect (C i j) ≤ 1/n := by
    by_cases e : i = j
    · simp [C,e,expect_const]
    have he (z : Fin k → Fin n) :
        average (fun _ => uniform (Fin n)) i (C i j) z = 1/n := by
      simp [average,C,e,update_of_ne (Ne.symm e),expect_uniform]
    unfold P
    rw [← average_invariant (fun _ => uniform (Fin n)) i,funext he,expect_const]
  apply (P.expect_mono h).trans
  simp only [expect_fintype_sum]
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j).trans_eq
  simp;ring

end Star

namespace SBM
open Pin Visibility.Star
variable {L : Type*} [Fintype L] {t b : ℝ} {n k : ℕ} [NeZero n] (M : SBM L)

open scoped Classical in
def listWeight (t : ℝ) (a : L) (x : Labels n L) (z : Fin k → Fin n) :=
  if Injective z then
    M.prior.weight a * (exp t * vacuum (fun i => t/n*M.kernel a (x i)) z) *
      ∏ j, M.kernel a (x (z j))
  else 0

def listError (t b : ℝ) (n k : ℕ) :=
  exp t * (((2*t^2*b^2+k*t*b)/n) + (k:ℝ)^2/n) * b^k

theorem weight_error (sm : Small (t/n) b) (hu : ∀ a c, M.kernel a c ≤ b)
    (a : L) (x : Labels n L) (z : Fin k → Fin n) :
    |M.listWeight t a x z - M.marked t a x z| ≤ M.prior.weight a *
      (exp t * (((2*t^2*b^2+k*t*b)/n) + hit duplicate z) * b^k) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hh := M.full a
  have hb := sm.hpos
  have ht : 0 < t := by simpa using (lt_div_iff₀ hn).mp sm.pos
  have hp : |∏ j, M.kernel a (x (z j))| ≤ b^k := by
    rw [Finset.abs_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ =>
      (abs_of_pos (M.positive a (x (z j)))).le.trans (hu _ _))).trans_eq
    simp
  unfold listWeight marked
  split
  · rename_i hz
    rw [show hit duplicate z = 0 by simp [duplicate,hit,hz],add_zero,
      ← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos hh]
    have he : -t * (empiricalMean (M.kernel a) x - 1) =
        t - t/n * ∑ i, M.kernel a (x i) := by
      rw [empiricalMean,expect_uniform,Fintype.card_fin]
      ring
    rw [he]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (vacuum_error hn sm (fun i => M.kernel a (x i)) (fun i => M.positive _ _)
        (fun i => hu _ _) z) hh.le) hp (abs_nonneg _) (by positivity)).trans_eq
    ring
  · rename_i hz
    rw [show hit duplicate z = 1 by simp [duplicate,hit,hz],zero_sub,abs_neg,
      abs_mul,abs_of_pos (mul_pos hh (exp_pos _))]
    have hm : 0 < empiricalMean (M.kernel a) x := expect_pos _ fun _ => M.positive _ _
    have he : exp (-t * (empiricalMean (M.kernel a) x - 1)) ≤
        exp t * ((2*t^2*b^2+k*t*b)/n + 1) := by
      apply le_trans (b := exp t) (exp_le_exp.mpr (by linarith [mul_pos ht hm]))
      exact le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left he hh.le) hp
      (abs_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _)

end SBM
end Visibility
