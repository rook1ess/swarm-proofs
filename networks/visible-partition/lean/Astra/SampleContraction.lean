module

public import Astra.SampleTest

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

variable {L I : Type} [Fintype L] [Fintype I]

abbrev Evaluator (L : Type) [Fintype L] := (Msg L → ℝ) → ℝ

def LinearEval (D : Evaluator L) := ∀ (f g : Msg L → ℝ), Continuous f → Continuous g →
  ∀ a b : ℝ, D (fun u => a*f u+b*g u) = a*D f + b*D g

def SampleBound (D : Evaluator L) (A r : ℝ) :=
  ∀ (k : ℕ) (f : Msg L → ℝ), SampleTest k f → |D f| ≤ A*r^k

theorem Prefix.cont {P : Msg L → FiniteLaw I} {j : ℕ} (hp : Prefix j P) (i : I) :
    Continuous (fun u => (P u).weight i) := by
  classical
  have h := hp 0 (fun a _ => if a = i then 1 else 0) (fun a =>
    .zero _ (by split <;> norm_num))
  simpa [expect] using h.cont

theorem Prefix.eval_cont {P : Msg L → FiniteLaw I} {j k : ℕ} (hp : Prefix j P)
    {T : Msg L → Msg L} (ht : Continuous T) {f : I → Msg L → ℝ}
    (hf : ∀ i, SampleTest k (f i)) :
    Continuous (fun u => (P u).expect fun i => f i (T u)) :=
  continuous_finsetSum _ fun i _ => (hp.cont i).mul ((hf i).cont.comp ht)

structure CommonPart (T : Msg L → Msg L) (δ : ℝ) (q : FiniteLaw L)
    (Q : L → FiniteLaw L) : Prop where
  range : δ ∈ Set.Icc (0:ℝ) 1
  cont : Continuous T
  split : ∀ (u : Msg L) (f : L → ℝ),
    (T u).dist.expect f = δ*q.expect f + (1-δ)*(u.dist.output Q).expect f

variable {T : Msg L → Msg L} {δ A r : ℝ} {q : FiniteLaw L} {Q : L → FiniteLaw L}
  {D : Evaluator L}

theorem CommonPart.estimate (h : CommonPart T δ q Q) (hd : LinearEval D)
    (hb : SampleBound D A r)
    (k : ℕ) (j : ℕ) {P : Msg L → FiniteLaw I} (hp : Prefix j P)
    (f : I → Msg L → ℝ) (hf : ∀ i, SampleTest k (f i)) :
    |D (fun u => (P u).expect fun i => f i (T u))| ≤
      A*r^j*(δ+(1-δ)*r)^k := by
  induction k generalizing j I with
  | zero =>
    have he (i : I) : f i = fun u => f i (T u) := by
      generalize hv : f i = g
      have hi := hf i; rw [hv] at hi
      cases hi; rfl
    have ht i : SampleTest 0 (fun u => f i (T u)) := (he i) ▸ hf i
    simpa only [zero_add,pow_zero,mul_one] using!
      hb _ _ (hp 0 (fun i u => f i (T u)) ht)
  | succ k ih =>
    have he (i : I) : ∃ g : L → Msg L → ℝ, (∀ z, SampleTest k (g z)) ∧
        f i = fun u => u.dist.expect fun z => g z u := by
      generalize hv : f i = a
      have hi := hf i; rw [hv] at hi
      cases hi with
      | step g hg => exact ⟨g,hg,rfl⟩
    choose g hg heq using he
    let G (v : I × L) := g v.1 v.2
    have hG (v : I × L) : SampleTest k (G v) := hg _ _
    let F (R : Msg L → FiniteLaw (I × L)) (u : Msg L) := (R u).expect fun v => G v (T u)
    have hu : (fun u => (P u).expect fun i => f i (T u)) = fun u =>
        δ*F (fun v => (P v).bind fun _ => q) u +
        (1-δ)*F (fun v => (P v).bind fun _ => v.dist.output Q) u := by
      funext u
      simp only [heq,F,G,expect_bind,h.split,expect_add,expect_mul_left]
    rw [hu,hd _ _ ((hp.fixed q).eval_cont h.cont hG) ((hp.next Q).eval_cont h.cont hG)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg h.range.1,abs_of_nonneg (sub_nonneg.mpr h.range.2)]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih j (hp.fixed q) G hG) h.range.1)
      (mul_le_mul_of_nonneg_left (ih (j+1) (hp.next Q) G hG) (sub_nonneg.mpr h.range.2))).trans_eq
    ring

theorem CommonPart.contract (h : CommonPart T δ q Q) (hd : LinearEval D)
    (hb : SampleBound D A r) {k : ℕ} {f : Msg L → ℝ} (hf : SampleTest k f) :
    |D (fun u => f (T u))| ≤ A*(δ+(1-δ)*r)^k := by
  simpa only [pow_zero,mul_one,expect_const] using!
    h.estimate hd hb k 0 (Prefix.nil (uniform Unit)) (fun _ => f) (fun _ => hf)

end Astra
