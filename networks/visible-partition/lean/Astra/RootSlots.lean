module

public import Astra.HitStep

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw Signal Binary MeasureTheory Supply

variable {L Y : Type} [Fintype L] [Nontrivial L] [Fintype Y]
    (S : Sym L) (D : Direction L Y) (p : FiniteLaw L) (f : C(Msg L,ℝ))

theorem Direction.vertex_pay :
    p.readPay (D.vertexRead S).send f = S.transfer D.law f p.message := by
  have he y : (D.vertexRead S).mix p y = S.link p.message (D.msg y) := (S.link_rows p.message (D.msg y)).symm
  have hu (y : Y) : ((D.vertexRead S).revise p y).message = S.revise p.message (D.msg y) := by
    apply Subtype.ext
    funext a
    simp only [message,Signal.revise,he]
    rfl
  rw [readPay,← Signal.revise_after]
  simp only [hu,Sym.transfer,ContinuousMap.coe_mk,law,atoms_int,Sym.advanceTest,expect,output_eq,he,mul_assoc]
  rfl

theorem Direction.flag_pay (n : ℕ) [NeZero n] :
    (coin (unitRate n)).expect (fun b => p.readPay (D.rootMark S b).send f) =
      S.slot (unitRate n) D.law f p.message := by
  rw [coin_mean ⟨(unitRate_pos _).le,unitRate_le _⟩,Sym.slot_eq]
  simp only [Direction.rootMark,↓reduceIte,Bool.false_eq_true,vertex_pay]
  rw [readPay,after_neutral]

namespace RootPlan
variable (P : RootPlan L)
def pay (f : Msg L → ℝ) :=
  P.flags.expect fun j => (uniform L).readPay (P.read j).send f

theorem pay_start : (start L).pay f = f (origin L) := by
  change (uniform Unit).expect (fun _ => (uniform L).after (Signal.empty L).send (fun q => f q.message)) = _
  rw [expect_const,Signal.after_empty]
  rfl

theorem pay_next (n : ℕ) [NeZero n] :
    (P.next S n D).pay f = P.pay (S.slot (unitRate n) D.law f) := by
  change (P.flags.bind (fun _ => coin (unitRate n))).expect (fun j => (uniform L).readPay
    ((P.read j.1).both (D.rootMark S j.2)).send f) = _
  simp only [pay,expect_bind,readPay,after_both]
  apply expect_congr
  intro i
  unfold after
  rw [swap_expect]
  exact expect_congr _ fun _ => D.flag_pay S _ f n

end RootPlan

namespace Sym
variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] (S : Sym L)
    {n : ℕ} [NeZero n] {t : ℝ} (s : Small (t/n) S.upper)
    (p : FiniteLaw (Labels n L)) (P : RootPlan L) {k : ℕ} {f : Msg L → ℝ}
    (hf : SampleTest k f)

def hitFee (t : ℝ) (p : FiniteLaw (Labels n L)) :=
  (uniform L).expect (fun b => Real.exp (n*(2*(t/n*S.upper))) *
    (|∑ i, t/n*(S.row b (siteBelief p i)-1)| + n*(4*(t/n*S.upper)^2)))

omit [NeZero n] in
include s hf in
theorem proxy_to_hits :
    |S.proxyMean P t f p-P.pay (S.hitTest (siteBelief p) (t/n) f)| ≤
      3*((k:ℝ)+1)*S.hitFee t p := by
  rw [proxyMean,RootPlan.pay,← expect_sub,← P.flags.expect_const (3*_ * _)]
  apply abs_expect_dom
  intro j
  rw [rootValue,readPay,readPay]
  erw [after_combine _ (P.read j).send (fun b => trial (S.starMeans p b) (t/n)),← after_sub]
  have he : (fun b => trial (S.starMeans p b) (t/n)) =
      S.hitChannel (siteBelief p) (t/n) := by
    funext b
    rw [funext (S.mean_row p b)]
    rfl
  rw [he]
  have hh := abs_expect_dom ((uniform L).output (P.read j).send)
    (fun y => S.hit_error (siteBelief p) ((uniform L).posterior (P.read j).send y) s hf)
  rw [expect_mul_left] at hh
  apply hh.trans_eq
  rw [hitFee]
  congr 1
  exact after_linear _ _ _

end Sym
end Astra
