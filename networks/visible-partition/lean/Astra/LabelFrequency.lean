module

public import Astra.AverageEnergy

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Function

theorem FiniteLaw.project_var {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteLaw X) (K : X → FiniteLaw Y) (f : X → ℝ) :
    (p.output K).covariance (fun y => (p.posterior K y).expect f)
      (fun y => (p.posterior K y).expect f) ≤ p.covariance f f := by
  have hh : p.after K (fun r => r.expect f^2) ≤ p.expect (fun x => f x^2) := by
    exact (p.after_mono K fun r => r.sq_expect_le_expect_sq f).trans_eq (p.after_linear K _)
  unfold covariance
  rw [replica_marginal]
  apply sub_le_sub _ le_rfl
  simpa only [after,sq] using! hh

variable {L : Type} [Fintype L] [DecidableEq L] {n : ℕ} [NeZero n]
def frequency (a : L) (x : Labels n L) :=
  (uniform (Fin n)).expect fun i => if x i = a then (1:ℝ) else 0

theorem empirical_frequency (p : FiniteLaw (Labels n L)) (a : L) :
    evalLaw (empirical p) (fun u => u.val a) = p.expect (frequency a) := by
  rw [evalLaw,empirical_int]
  unfold frequency
  rw [swap_expect p (uniform (Fin n))]
  rfl

omit [Fintype L] in
theorem frequency_move (a : L) : Osc (frequency (n := n) a) (fun _ => 1/(n:ℝ)) := by
  intro x i b c
  rw [frequency,frequency,← expect_sub,expect_uniform,Fintype.card_fin,Finset.sum_eq_single i]
  · rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    split <;> split <;> norm_num
  · intro j _ hj
    rw [update_of_ne hj,update_of_ne hj,sub_self]
  · simp

theorem Model.frequency_var [Nonempty L] (M : Model L) (a : L) :
    (M.iid n).covariance (frequency a) (frequency a) ≤ 1/(n:ℝ) := by
  apply (variance_coarse (fun _ : Fin n => M.prior) (frequency_move a)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem Model.first_variance [Nonempty L] (M : Model L) {Y : Type} [Fintype Y]
    (K : Labels n L → FiniteLaw Y) (a : L) :
    Sym.fluctuation ((M.iid n).output K) (fun y => empirical ((M.iid n).posterior K y))
      (fun u => u.val a) ≤ 1/(n:ℝ) := by
  simp only [Sym.fluctuation,empirical_frequency]
  exact ((M.iid n).project_var K (frequency a)).trans (M.frequency_var a)

end Astra
