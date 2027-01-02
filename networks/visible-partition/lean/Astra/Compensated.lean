module

public import Astra.MarkBudget

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw
variable {X Y : Type*} [Fintype X] [Fintype Y] (R : Signal X Y) (p : FiniteLaw X)

theorem forecast_upper (r : FiniteLaw X) :
    r.expect (fun x => (R.send x).expect (R.logMix p)) ≤ R.cost r := by
  rw [← output_expect,cost]
  have hh : (r.output R.send).expect (fun y => R.mix p y / R.mix r y) = 1 := by
    refine Eq.trans ?_ (R.base_mean p)
    apply Finset.sum_congr rfl
    intro y _
    simp only [output_eq,mul_assoc,mul_div_cancel₀ _ (R.mix_pos r y).ne']
  have he (y : Y) : R.logMix p y - R.logMix r y ≤ R.mix p y / R.mix r y - 1 := by
    rw [logMix,logMix,← Real.log_div (R.mix_pos _ _).ne' (R.mix_pos _ _).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (R.mix_pos _ _) (R.mix_pos _ _))
  have h := (r.output R.send).expect_mono he
  rw [expect_sub,expect_sub,hh,expect_const,sub_self,sub_nonpos] at h
  exact h

omit [Fintype X] in
theorem batch_expect (k : ℕ) (x : X) (f : (Fin (k+1) → Y) → ℝ) :
    ((R.copies (k+1)).send x).expect f =
      (R.send x).expect (fun y => ((R.copies k).send x).expect (fun v =>
        f (adjoin Y k (y,v)))) := by
  have he := Fintype.sum_equiv (adjoin Y k)
    (fun z => ((R.both (R.copies k)).send x).weight z * f (adjoin Y k z))
    (fun v => ((R.copies (k+1)).send x).weight v * f v)
    (fun z => by simp [send,both,copies,FiniteLaw.bind,pi,adjoin,Fin.prod_univ_succ])
  refine he.symm.trans ?_
  change ((R.both (R.copies k)).send x).expect (fun z => f (adjoin Y k z)) = _
  rw [both_send,expect_bind]

theorem batch_log (k : ℕ) (y : Y) (v : Fin k → Y) :
    (R.copies (k+1)).logMix p (adjoin Y k (y,v)) =
      R.logMix p y + (R.copies k).logMix (R.revise p y) v := by
  rw [revise_log,add_sub_cancel]
  simp [logMix,mix,adjoin,copies,both,Fin.prod_univ_succ]

def residual : (k : ℕ) → FiniteLaw X → X → (Fin k → Y) → ℝ
  | 0, _, _, _ => 0
  | k+1, r, x, v =>
    (R.logMix r (v 0) - (R.send x).expect (R.logMix r)) +
      residual k (R.revise r (v 0)) x (Fin.tail v)

theorem residual_cons (k : ℕ) (x : X) (y : Y) (v : Fin k → Y) :
    R.residual (k+1) p x (adjoin Y k (y,v)) =
    (R.logMix p y - (R.send x).expect (R.logMix p)) +
      R.residual k (R.revise p y) x v := by
  simp [residual,adjoin]

theorem residual_zero (k : ℕ) (x : X) :
    ((R.copies k).send x).expect (R.residual k p x) = 0 := by
  induction k generalizing p with
  | zero => simp [residual]
  | succ k ih =>
    rw [batch_expect]
    simp only [residual_cons,expect_add,ih,expect_const,add_zero,expect_sub,sub_self]

theorem residual_bound {v : ℝ} (hv : ∀ r x, (R.send x).covariance (R.logMix r) (R.logMix r) ≤ v)
    (k : ℕ) (x : X) :
    ((R.copies k).send x).expect (fun z => (R.residual k p x z)^2) ≤ k*v := by
  induction k generalizing p with
  | zero => simp [residual]
  | succ k ih =>
    rw [batch_expect]
    have h (y : Y) : ((R.copies k).send x).expect (fun z =>
        R.residual (k+1) p x (adjoin Y k (y,z)) ^2) ≤
        (R.logMix p y - (R.send x).expect (R.logMix p))^2+k*v := by
      simp only [residual_cons,add_sq,expect_add,expect_mul_left,residual_zero,
        expect_const,mul_zero,add_zero]
      exact add_le_add le_rfl (ih _)
    apply ((R.send x).expect_mono h).trans
    rw [expect_add,expect_const,Nat.cast_succ,add_mul,one_mul,add_comm (_*v)]
    apply add_le_add _ le_rfl
    simpa only [covariance_centered,sq] using! hv p x

theorem residual_score (k : ℕ) (q : FiniteLaw X) (v : Fin k → Y) :
    (R.copies k).logMix p v - q.expect (fun x => R.residual k p x v) ≤ k*R.cost q := by
  induction k generalizing p with
  | zero => simp [residual,logMix,mix,copies]
  | succ k ih =>
    obtain ⟨⟨y,z⟩,rfl⟩ := (adjoin Y k).surjective v
    simp only [batch_log,residual_cons,expect_add,expect_sub,expect_const,Nat.cast_succ]
    linarith only [ih (R.revise p y) z, R.forecast_upper p q]

end Astra.Signal
