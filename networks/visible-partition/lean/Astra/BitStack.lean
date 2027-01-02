module

public import Astra.BitOrder
public import Astra.Taylor

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary

namespace Binary
variable {X I : Type*} [Fintype I] [DecidableEq I] [Fintype X] {w : X → I → ℝ}
    {δ h : ℝ}

theorem stack_signal (s : Small δ h) (hw : Bounded w h) (p : FiniteLaw X) :
    (signal s hw).cost p = (Signal.stack (fun i =>
      bit s (w := fun x => w x i) (fun x => hw x i))).cost p := by
  apply Signal.cost_equiv _ _ p (Equiv.refl _)
  · intro v
    simp [signal,trial,Signal.stack,bit]
  · intro x v
    simp only [signal,nullMass,trial,Signal.stack,pi,Equiv.refl_apply,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi := valid s hw x i
    simp only [bit,coin,mul_one,clip_eq hi.1.le hi.2.le,clip_eq s.domain.1.le s.domain.2.le]
    cases v i <;> simp [s.pos.ne']

end Binary
namespace Sym
variable {L : Type*} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
  {δ : ℝ} {n : ℕ}

def edgeBit (s : Small δ S.upper) (e : Edge n) :=
  bit s (w := fun x => S.model.weights n x e) (fun x => S.bounded n x e)

theorem edgeBit_range (s : Small δ S.upper) (e : Edge n) (p : FiniteLaw (Labels n L))
    (hr : S.r ≤ 1/2) (hd : δ ≤ S.r*qreal L) :
    let z := pair p e.val.1 e.val.2
    (1-8*(S.r*qreal L))*(δ*S.r^2*z^2) ≤ 2*(S.edgeBit s e).cost p ∧
      2*(S.edgeBit s e).cost p ≤ (1+8*(S.r*qreal L))*(δ*S.r^2*z^2) := by
  let w := fun x => S.model.weights n x e
  let z := pair p e.val.1 e.val.2
  have he : p.expect w = 1+S.r*z := by
    simp only [w,z,Model.weights,model,assort,W,expect_add,expect_mul_left,expect_const,pair]
  have ha : |z| ≤ qreal L := p.abs_expect_le (fun x => C_abs (x e.val.1) (x e.val.2))
  have hb : |p.expect w-1| ≤ S.r*qreal L := by
    rw [he,add_sub_cancel_left,abs_mul,abs_of_pos S.hr.1]
    exact mul_le_mul_of_nonneg_left ha S.hr.1.le
  have hl : 1/2 ≤ p.expect w := by
    have hh : -1 ≤ z := (p.expect_const (-1)).symm.le.trans (p.expect_mono
      fun x => C_min (x e.val.1) (x e.val.2))
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hh S.hr.1.le]
  have h := bit_range s (w := w) (fun x => S.bounded n x e) p hd hb hl
  simp only [he,add_sub_cancel_left,mul_pow,← mul_assoc δ] at h
  exact h

end Sym
end Astra
