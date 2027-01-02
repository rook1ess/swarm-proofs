module

public import Astra.Sensitivity

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Direction

namespace Signal
variable {X Y Z V U : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V] [Fintype U]
    (N : Signal X U) (K : Signal X Y) (A : Signal X V) (R : Signal X Z) (p : FiniteLaw X)

def span := p.after N.send (fun r => r.after R.send (fun s =>
  s.after N.send N.cost)) - N.cost p

theorem span_nonneg : 0 ≤ N.span R p := by
  apply sub_nonneg.mpr
  apply (N.cost_mono p N.send).trans
  exact p.after_mono _ fun r => (N.cost_mono r _).trans
    (r.after_mono _ fun s => N.cost_mono s _)

/-- The initial single observation N can be exchanged for any less informative mark. -/
def Soft (C : ℝ) := ∀ p : FiniteLaw X,
    p.after N.send (K.sensitivity R) ≤ C * p.after K.send (N.span R)

theorem soft_empty : Soft N (empty X) R 0 := by
  intro r
  simp only [after,sensitivity_empty,expect_const,zero_mul,le_refl]

variable {N K R A} {c d : ℝ}

theorem Soft.mono (hc : Soft N K R c) (h : c ≤ d) : Soft N K R d := by
  intro p
  exact (hc p).trans (mul_le_mul_of_nonneg_right h (p.after_nonneg _ (N.span_nonneg R)))

theorem Soft.both (hc : Soft N K R c) (hd : Soft N A R d) : Soft N (K.both A) R (c+d) := by
  intro p
  apply (p.after_mono _ (K.sensitivity_both A R)).trans
  rw [after_add,after_comm p N.send A.send,after_comm p N.send K.send,
    add_mul,after_both]
  apply add_le_add
  · apply (p.after_mono _ hc).trans
    rw [after_mul,after_comm]
  · apply (p.after_mono _ hd).trans
    rw [after_mul]

theorem Soft.equiv (e : Y ≃ V) (hq : ∀ y, K.base.weight y = A.base.weight (e y))
    (hl : ∀ x y, K.lr x y = A.lr x (e y)) (hc : Soft N K R c) : Soft N A R c := by
  have he (x) (f : V → ℝ) : (K.send x).expect (fun y => f (e y)) = (A.send x).expect f := by
    apply Fintype.sum_equiv e
    intro y
    simp only [send,hq,hl]
  have hr (p : FiniteLaw X) (y : Y) : K.revise p y = A.revise p (e y) :=
    ext_weight fun x => by simp only [revise,mix,hl]
  have hs : K.sensitivity R = A.sensitivity R := by
    ext p
    unfold sensitivity
    refine p.expect_congr fun x => expect_congr _ fun z => ?_
    have hv (f : V → ℝ) :
        (K.send x).covariance (fun y => f (e y)) (fun y => f (e y)) =
        (A.send x).covariance f f := by rw [covariance,he x (fun y => f y*f y),he,covariance]
    have ht : K.deltaLog R p z = fun y => A.deltaLog R p z (e y) :=
      funext fun y => by simp only [deltaLog,hr]
    rw [ht]; exact hv _
  intro p
  rw [← hs,← after_equiv K A p e hq hl]
  exact hc p

theorem Soft.copies (hc : Soft N K R c) (k : ℕ) : Soft N (K.copies k) R (k*c) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine (soft_empty N R).equiv (Equiv.ofUnique _ _) ?_ ?_
    · intro y; simp [empty,uniform,Signal.copies,pi]
    · intro x y; simp [empty,Signal.copies]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k : ℝ)*c) c]
    refine (hc.both ih).equiv (adjoin Y k) ?_ ?_
    · intro y; simp [Signal.both,Signal.copies,pi,FiniteLaw.bind,adjoin,Fin.prod_univ_succ]
    · intro x y; simp [Signal.both,Signal.copies,adjoin,Fin.prod_univ_succ]

end Signal
end Astra
