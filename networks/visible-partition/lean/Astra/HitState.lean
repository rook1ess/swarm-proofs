module

public import Astra.IdleProduct

@[expose] public section
noncomputable section
namespace Astra
open Real FiniteLaw Binary MeasureTheory

def singleMsg {L : Type} [Fintype L] (x : Msg L) : Law L := ⟨Measure.dirac x,inferInstance⟩
theorem singleMsg_int {L : Type} [Fintype L] (x : Msg L) (f : Msg L → ℝ) :
    ∫ u, f u ∂(singleMsg x).toMeasure = f x := integral_dirac f x

namespace Sym
variable {L : Type} [Fintype L] (S : Sym L)
    {n : ℕ} (v : Children L n) (x : Msg L) (g : Obs (Fin n))

def hitState : {m : ℕ} → Children L m → Obs (Fin m) → Msg L
  | 0, _, _ => x
  | _+1, u, y =>
    let r := hitState (Fin.tail u) (Fin.tail y)
    if y 0 then S.revise r (u 0) else r

def hitScale : {m : ℕ} → Children L m → Obs (Fin m) → ℝ
  | 0, _, _ => 1
  | _+1, u, y =>
    let r := S.hitState x (Fin.tail u) (Fin.tail y)
    hitScale (Fin.tail u) (Fin.tail y) * (if y 0 then S.link r (u 0) else 1)

theorem hitScale_pos : 0 < S.hitScale x v g := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    rw [hitScale]
    refine mul_pos (ih _ _) ?_
    split
    · exact S.link_pos _ _
    · exact one_pos

theorem hitState_weight (a : L) :
    S.hitScale x v g * (S.hitState x v g).val a = x.val a * hits (fun i => S.row a (v i)) g := by
  induction n with
  | zero => simp [hitScale,hitState,hits]
  | succ n ih =>
    have he := ih (Fin.tail v) (Fin.tail g)
    rw [hits,Fin.prod_univ_succ,mul_comm (if g 0 then S.row a (v 0) else 1),← mul_assoc]
    simp only [hits,Fin.tail] at he
    erw [← he]
    simp only [hitScale,hitState]
    cases g 0 <;> simp only [Bool.false_eq_true,↓reduceIte,mul_one]
    rw [mul_assoc,S.revise_weight,← mul_assoc]

def hitTest (t : ℝ) (f : Msg L → ℝ) (x : Msg L) :=
  (trial (fun _ : Fin n => 1) t).expect (fun g => S.hitScale x v g * f (S.hitState x v g))

end Sym
end Astra
