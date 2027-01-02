module

public import Astra.ResidualMoment

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

namespace FiniteLaw
variable {X : Type} [Fintype X] (p q : FiniteLaw X)

def Dom (c : ℝ) := ∀ x, p.weight x ≤ c*q.weight x

theorem Dom.transfer {p q : FiniteLaw X} {c : ℝ} (h : p.Dom q c)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    p.expect f ≤ c*q.expect f := by
  simp only [expect,Finset.mul_sum,← mul_assoc]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hf x)

theorem Dom.var {p q : FiniteLaw X} {c : ℝ} (h : p.Dom q c) (f : X → ℝ) :
    p.covariance f f ≤ c*q.covariance f f := by
  apply (p.covariance_le f (q.expect f)).trans
  rw [q.covariance_centered]
  simp only [sq]
  exact h.transfer fun _ => mul_self_nonneg _

theorem centered_product (f g : X → ℝ) :
    p.expect (fun x => (f x-p.expect f)*g x) = p.covariance f g := by
  simp only [covariance,sub_mul,expect_sub,expect_mul_left]

theorem secondCenter (f : X → ℝ) :
    p.covariance f f = p.expect (fun x => (f x-p.expect f)^2) := by
  rw [covariance_centered]; simp only [sq]

end FiniteLaw

namespace Signal
variable {X Y : Type} [Fintype X] [Fintype Y]
  (N : Signal X Y) (p q : FiniteLaw X)

def centered (y : Y) (x : X) := N.lr x y-N.mix p y
def cov (y z : Y) := p.covariance (fun x => N.lr x y) (fun x => N.lr x z)
def innerCov := N.base.expect (fun y => N.base.expect (fun z => N.cov p y z*N.cov q y z))
def corr := N.innerCov p p

theorem centered_cov (y z : Y) :
    p.expect (fun x => N.centered p y x*N.centered p z x) = N.cov p y z :=
  (p.covariance_centered _ _).symm

theorem inner_comm : N.innerCov p q = N.innerCov q p :=
  N.base.expect_congr fun _ => N.base.expect_congr fun _ => mul_comm _ _

def pairing (x v : X) :=
  N.base.expect (fun y => N.centered p y x * N.centered q y v)

theorem inner_square :
    N.innerCov p q = p.expect (fun x => q.expect (fun v => N.pairing p q x v^2)) := by
  have he (x v : X) : N.pairing p q x v ^ 2 = N.base.expect fun y =>
      N.base.expect fun z => N.centered p y x*N.centered p z x *
        (N.centered q y v*N.centered q z v) := by
    rw [sq,pairing,← expect_mul_right]
    apply N.base.expect_congr
    intro y
    rw [← expect_mul_left]
    exact N.base.expect_congr fun _ => by ring
  simp only [he]
  unfold innerCov
  simp_rw [swap_expect q N.base,swap_expect p N.base]
  simp only [expect_mul_right,centered_cov,expect_mul_left]

theorem corr_nonneg : 0 ≤ N.corr p :=
  expect_nonneg _ fun _ => expect_nonneg _ fun _ => mul_self_nonneg _

theorem corr_formula :
    N.corr p = N.base.expect (fun y => N.base.expect (fun z => N.cov p y z ^ 2)) := by
  simp only [sq,corr,innerCov]

end Signal
end Astra
