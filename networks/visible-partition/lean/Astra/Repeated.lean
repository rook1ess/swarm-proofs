module

public import Astra.Sequential

@[expose] public section
noncomputable section
namespace Astra.Signal
open FiniteLaw

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (K : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

theorem cost_equiv (e : Y ≃ Z) (hq : ∀ y, K.base.weight y = R.base.weight (e y))
    (hl : ∀ x y, K.lr x y = R.lr x (e y)) : K.cost p = R.cost p := by
  rw [cost_eq,cost_eq]
  apply Fintype.sum_equiv e
  intro y
  simp only [mix,hq,hl]

theorem after_equiv (e : Y ≃ Z) (hq : ∀ y, K.base.weight y = R.base.weight (e y))
    (hl : ∀ x y, K.lr x y = R.lr x (e y)) (F : FiniteLaw X → ℝ) :
    p.after K.send F = p.after R.send F := by
  have hs (x y) : (K.send x).weight y = (R.send x).weight (e y) := by simp only [send,hq,hl]
  have ho (y) : (p.output K.send).weight y = (p.output R.send).weight (e y) :=
    p.expect_congr fun x => hs x y
  have he (y) : p.posterior K.send y = p.posterior R.send (e y) :=
    ext_weight fun x => by simp only [posterior,hs,ho]
  apply Fintype.sum_equiv e
  intro y
  simp only [ho,he]

def copies (k : ℕ) : Signal X (Fin k → Y) where
  base := pi fun _ => K.base
  lr x v := ∏ i, K.lr x (v i)
  pos x v := Finset.prod_pos fun _ _ => K.pos _ _
  avg x := by
    rw [expect_pi_product _ (fun _ => K.lr x)]
    simp [avg]

omit [Fintype X] in
theorem copies_send (k : ℕ) (x : X) :
    (K.copies k).send x = pi (fun _ : Fin k => K.send x) := by
  apply ext_weight; intro v
  simp only [send,copies,pi,Finset.prod_mul_distrib]

def adjoin (Y : Type*) (k : ℕ) : Y × (Fin k → Y) ≃ (Fin (k+1) → Y) :=
  Fin.consEquiv (fun _ => Y)

theorem copies_step (k : ℕ) :
    (K.copies (k+1)).cost p = K.cost p + p.after K.send (K.copies k).cost := by
  rw [← cost_both]
  symm
  apply cost_equiv _ _ _ (adjoin Y k)
  · intro y
    simp [both,copies,FiniteLaw.bind,pi,adjoin,Fin.prod_univ_succ]
  · intro x y
    simp [both,copies,adjoin,Fin.prod_univ_succ]

theorem copies_after (k : ℕ) (F : FiniteLaw X → ℝ) :
    p.after (K.copies (k+1)).send F =
      p.after K.send (fun r => r.after (K.copies k).send F) := by
  rw [← after_both]
  symm
  apply after_equiv _ _ _ (adjoin Y k)
  · intro y
    simp [both,copies,FiniteLaw.bind,pi,adjoin,Fin.prod_univ_succ]
  · intro x y
    simp [both,copies,adjoin,Fin.prod_univ_succ]

theorem copies_zero : (K.copies 0).cost p = 0 := by
  rw [cost_eq]; simp [mix,copies,Λ]

theorem copies_bounds (k : ℕ) :
    k*K.cost p ≤ (K.copies k).cost p ∧
    (K.copies k).cost p ≤ k*p.after (K.copies k).send K.cost := by
  induction k generalizing p with
  | zero => simp [copies_zero]
  | succ k ih =>
    rw [copies_step,copies_after]
    push_cast
    constructor
    · have h := (p.output K.send).expect_mono fun y => (ih (p.posterior K.send y)).1
      rw [expect_mul_left] at h
      have h' := mul_le_mul_of_nonneg_left (K.cost_mono p K.send) (Nat.cast_nonneg k)
      unfold after at *
      linarith
    · have h := (p.output K.send).expect_mono fun y => (ih (p.posterior K.send y)).2
      rw [expect_mul_left] at h
      have h' := K.cost_mono p (K.copies (k+1)).send
      rw [copies_after] at h'
      unfold after at *
      linarith

end Astra.Signal
