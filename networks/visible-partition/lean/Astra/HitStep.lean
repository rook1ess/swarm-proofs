module

public import Astra.HitRead

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Binary MeasureTheory
variable {L : Type} [Fintype L] {n : ℕ}

theorem coin_cons (t : ℝ) (g : Obs (Fin (n+1)) → ℝ) :
    (trial (fun _ => 1) t).expect g =
      (trial (fun _ : Fin n => 1) t).expect (fun z =>
        (coin t).expect (fun b => g (Fin.cons b z))) := by
  let e := Signal.adjoin Bool n
  have he := Fintype.sum_equiv e
    (fun z => ((coin t).bind (fun _ => trial (fun _ : Fin n => 1) t)).weight z*g (e z))
    (fun z => (trial (fun _ => 1) t).weight z*g z)
    (fun z => by simp [trial,pi,FiniteLaw.bind,e,Signal.adjoin,Fin.prod_univ_succ])
  refine he.symm.trans ?_
  change ((coin t).bind (fun _ => trial (fun _ : Fin n => 1) t)).expect (fun z => g (e z)) = _
  rw [expect_bind,swap_expect]
  rfl

namespace Sym
variable (S : Sym L) (f : C(Msg L,ℝ)) (x : Msg L)

def slot (a : ℝ) (μ : Law L) (f : C(Msg L,ℝ)) : C(Msg L,ℝ) :=
  a • S.transfer μ f + (1-a) • f

theorem slot_eq (a : ℝ) (μ : Law L) :
    S.slot a μ f x = a*S.transfer μ f x + (1-a)*f x := rfl

theorem hit_start (v : Children L 0) (t : ℝ) : S.hitTest v t f x = f x := by
  simp only [hitTest,hitScale,hitState,one_mul,expect_const]

theorem hit_next (v : Children L (n+1)) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    S.hitTest v a f x = S.hitTest (Fin.tail v) a (S.slot a (singleMsg (v 0)) f) x := by
  rw [hitTest,coin_cons,hitTest]
  apply expect_congr
  intro g
  rw [coin_mean ha,slot_eq]
  simp only [hitScale,hitState,Fin.cons_zero,Fin.tail_cons,↓reduceIte,Bool.false_eq_true,
    transfer,ContinuousMap.coe_mk,singleMsg_int,advanceTest]
  ring

end Sym
end Astra
