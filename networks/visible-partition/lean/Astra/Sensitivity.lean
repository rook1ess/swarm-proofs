module

public import Astra.Revision

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

namespace FiniteLaw
variable {Y Z : Type*} [Fintype Y] [Fintype Z] (p : FiniteLaw Y) (q : FiniteLaw Z)

theorem var_mix (f : Y → Z → ℝ) :
    p.covariance (fun y => q.expect (f y)) (fun y => q.expect (f y)) ≤
      q.expect (fun z => p.covariance (fun y => f y z) (fun y => f y z)) := by
  simp only [covariance_centered]
  rw [swap_expect q p, swap_expect p q f]
  apply p.expect_mono
  intro y
  rw [← expect_sub]
  simpa only [sq] using! q.sq_expect_le_expect_sq (fun z => f y z-p.expect (fun i => f i z))

theorem var_prod (f : Y × Z → ℝ) :
    (p.bind fun _ => q).covariance f f ≤
      q.expect (fun z => p.covariance (fun y => f (y,z)) (fun y => f (y,z))) +
      p.expect (fun y => q.covariance (fun z => f (y,z)) (fun z => f (y,z))) := by
  rw [variance_bind,add_comm]
  exact add_le_add (p.var_mix q fun y z => f (y,z)) le_rfl

end FiniteLaw

namespace Signal
variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    (K : Signal X Y) (A : Signal X V) (R : Signal X Z) (p : FiniteLaw X)

def deltaLog (z : Z) (y : Y) := R.logMix (K.revise p y) z

/-- Expected conditional variance in the old data, at fixed labels and fixed new data. -/
def sensitivity := p.expect fun x => (R.send x).expect fun z =>
  (K.send x).covariance (K.deltaLog R p z) (K.deltaLog R p z)

theorem sensitivity_both :
    (K.both A).sensitivity R p ≤ p.after A.send (K.sensitivity R) +
      p.after K.send (A.sensitivity R) := by
  let F (r : FiniteLaw X) x := (R.send x).expect fun z =>
      (K.send x).covariance (K.deltaLog R r z) (K.deltaLog R r z)
  let G (r : FiniteLaw X) x := (R.send x).expect fun z =>
      (A.send x).covariance (A.deltaLog R r z) (A.deltaLog R r z)
  rw [show p.after A.send (K.sensitivity R) = _ from A.revise_disint p F,
      show p.after K.send (A.sensitivity R) = _ from K.revise_disint p G,← expect_add]
  apply p.expect_mono
  intro x
  unfold F G
  rw [swap_expect (A.send x) (R.send x),swap_expect (K.send x) (R.send x),← expect_add]
  apply expect_mono
  intro z
  rw [both_send]
  apply ((K.send x).var_prod _ _).trans_eq
  apply congrArg₂ (·+·)
  · simp only [deltaLog,revise_both,revise_swap K A]; rfl
  · simp only [deltaLog,revise_both]; rfl

theorem sensitivity_empty : (empty X).sensitivity R p = 0 := by
  simp [sensitivity,covariance,empty,expect,send,uniform]

def changeLog (v : Y × Z) := K.deltaLog R p v.2 v.1

theorem mean_changeLog :
    (p.output (K.both R).send).expect (K.changeLog R p) = p.after K.send R.cost := by
  have he : (K.changeLog R p) = fun v => (K.both R).logMix p v - K.logMix p v.1 := by
    ext v; exact revise_log K R p v.1 v.2
  rw [he,expect_sub]
  change (K.both R).cost p - _ = _
  rw [cost_both,both_expect]
  simp only [expect_const]
  exact add_sub_cancel_left _ _

theorem incrementVar_le :
    K.incrementVar R p ≤ (p.output (K.both R).send).covariance
      (K.changeLog R p) (K.changeLog R p) := by
  rw [covariance_centered,mean_changeLog,both_expect]
  unfold incrementVar
  apply Finset.sum_le_sum
  intro y _
  by_cases h : (p.output K.send).weight y = 0
  · rw [h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ ((p.output K.send).nonneg _)
  simp only [changeLog,deltaLog,revise_eq K p y h,← sq]
  have hh := ((p.posterior K.send y).output R.send).sq_expect_le_expect_sq
    (fun z => R.logMix (p.posterior K.send y) z - p.after K.send R.cost)
  rw [expect_sub,expect_const] at hh
  exact hh

end Signal
end Astra
