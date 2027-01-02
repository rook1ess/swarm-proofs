module

public import Astra.Commutation

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

/-- A finite experiment with likelihood relative to a reference distribution.
    Zero-mass reference observations are allowed. -/
structure Signal (X Y : Type*) [Fintype Y] where
  base : FiniteLaw Y
  lr : X → Y → ℝ
  pos : ∀ x y, 0 < lr x y
  avg : ∀ x, base.expect (lr x) = 1

namespace Signal
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (K : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

def send (x : X) : FiniteLaw Y where
  weight y := K.base.weight y * K.lr x y
  nonneg y := mul_nonneg (K.base.nonneg y) (K.pos x y).le
  total := K.avg x

def mix (y : Y) := p.expect fun x => K.lr x y
def logMix (y : Y) := Real.log (K.mix p y)
def cost := (p.output K.send).expect (K.logMix p)

theorem mix_pos (y : Y) : 0 < K.mix p y := p.expect_pos fun x => K.pos x y
theorem mix_interval {l h : ℝ} (hb : ∀ x y, K.lr x y ∈ Set.Icc l h) (y : Y) :
    K.mix p y ∈ Set.Icc l h := p.expect_interval fun x => hb x y

omit [Fintype X] in
theorem send_expect (x : X) (f : Y → ℝ) :
    (K.send x).expect f = K.base.expect (fun y => K.lr x y * f y) := by
  simp only [expect,send,mul_assoc]

theorem output_eq (y : Y) : (p.output K.send).weight y = K.base.weight y * K.mix p y :=
  p.expect_mul_left _ _

theorem base_mean : K.base.expect (K.mix p) = 1 := by
  unfold mix
  rw [swap_expect K.base p (fun y x => K.lr x y)]
  simp only [K.avg,p.expect_const]

theorem cost_eq : K.cost p = K.base.expect (fun y => Λ (K.mix p y)) := by
  have he : K.cost p = K.base.expect (fun y => K.mix p y * Real.log (K.mix p y)) := by
    simp only [cost,expect,output_eq,logMix,mul_assoc]
  rw [he]
  simp only [Λ,expect_add,expect_sub,base_mean,expect_const,sub_add_cancel]

theorem cost_nonneg : 0 ≤ K.cost p := by
  rw [cost_eq]
  exact expect_nonneg _ fun y => Λ_nonneg (K.mix_pos p y)

theorem cost_cap {h : ℝ} (hh : 1 ≤ h) (hb : ∀ x y, K.lr x y ≤ h) :
    K.cost p ≤ 4*h^2 := by
  rw [cost_eq]
  refine (expect_mono _ ?_).trans_eq (K.base.expect_const _)
  intro y
  have hk : K.mix p y ≤ h := (p.expect_mono (fun x => hb x y)).trans_eq (p.expect_const _)
  exact Binary.Λ_cap hh ⟨K.mix_pos p y,by linarith⟩

theorem cost_mono (B : X → FiniteLaw Z) : K.cost p ≤ p.after B K.cost := by
  rw [cost_eq,after]
  simp only [cost_eq]
  rw [swap_expect (p.output B) K.base]
  apply K.base.expect_mono
  intro y
  let a := K.mix p y
  let f := fun z => K.mix (p.posterior B z) y
  have ha : 0 < a := K.mix_pos _ _
  have hm : (p.output B).expect f = a := p.replica_marginal B _
  have hh (z) : Λ a + Real.log a * (f z - a) ≤ Λ (f z) := by
    have hp : 0 < f z := K.mix_pos _ _
    have he := Binary.Λ_remainder hp ha
    unfold Binary.remainder at he
    linarith [mul_nonneg ha.le (Λ_nonneg (div_pos hp ha))]
  have h := (p.output B).expect_mono hh
  rwa [expect_add,expect_mul_left,expect_sub,hm,expect_const,expect_const,sub_self,
    mul_zero,add_zero] at h

def both : Signal X (Y × Z) where
  base := K.base.bind (fun _ => R.base)
  lr x z := K.lr x z.1 * R.lr x z.2
  pos x z := mul_pos (K.pos _ _) (R.pos _ _)
  avg x := by simp only [expect_bind,expect_mul_left,avg,mul_one]

omit [Fintype X] in
theorem both_send (x : X) :
    (K.both R).send x = (K.send x).bind (fun _ => R.send x) := by
  apply ext_weight; intro z
  simp only [both,send,FiniteLaw.bind]; ring

theorem both_output (y : Y) (z : Z) :
    (p.output (K.both R).send).weight (y,z) =
      (p.output K.send).weight y * ((p.posterior K.send y).output R.send).weight z := by
  change p.expect (fun x => ((K.both R).send x).weight (y,z)) = _
  simp only [both_send,FiniteLaw.bind,output,expect,Finset.mul_sum]
  change _ = ∑ x, (p.output K.send).weight y * ((p.posterior K.send y).weight x * _)
  simp only [← mul_assoc,bayes]

end Signal
end Astra
