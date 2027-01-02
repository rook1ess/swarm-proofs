module

public import Astra.WeightedCov

@[expose] public section
noncomputable section
namespace Astra

theorem exp_capped {x M : ℝ} (hx : |x| ≤ M) :
    Real.exp x ≤ 1+x+(1+Real.exp M+1)*x^2 := by
  rcases le_total |x| 1 with h|h
  · have h₁ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
    nlinarith only [h₁,mul_nonneg (Real.exp_pos M).le (sq_nonneg x),sq_nonneg x]
  · have h₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans hx)
    have hv : 1 ≤ x^2 := by nlinarith [sq_abs x]
    nlinarith [mul_le_mul_of_nonneg_left hv (Real.exp_pos M).le,sq_nonneg (x+1)]

namespace Signal
open FiniteLaw
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (N : Signal X Y) (R : Signal X Z) (p : FiniteLaw X)

def lrProduct (x u : X) := R.base.expect (fun z => R.lr x z*R.lr u z)
def movement (z : Z) (y : Y) := p.expect (fun x => R.lr x z*N.centered p y x)
def displacement := R.base.expect fun z => N.base.expect fun y => (N.movement R p z y)^2
def chi := R.base.expect (fun z => (R.mix p z-1)^2)

theorem movement_eq (z : Z) (y : Y) :
    N.movement R p z y = R.mix p z*(N.mix (R.revise p z) y-N.mix p y) := by
  unfold movement centered
  simp only [mul_sub,expect_sub,expect_mul_right]
  rw [← revise_mix]; rfl

theorem chi_formula :
    R.chi p = p.expect (fun x => p.expect (fun u => R.lrProduct x u)) - 1 := by
  unfold chi lrProduct
  simp_rw [swap_expect p R.base]
  have he z : (R.mix p z-1)^2 = R.mix p z*R.mix p z-2*R.mix p z+1 := by ring
  simp only [he,expect_add,expect_sub,expect_const,expect_mul_left,base_mean,expect_mul_right]
  unfold mix
  ring

theorem displacement_eq :
    N.displacement R p =
      p.expect (fun x => p.expect (fun u => R.lrProduct x u*N.pairing p p x u)) := by
  have he z y : N.movement R p z y ^ 2 = p.expect (fun x => p.expect (fun u =>
      R.lr x z*R.lr u z*(N.centered p y x*N.centered p y u))) := by
    rw [sq,movement,← expect_mul_right]
    apply p.expect_congr
    intro x
    rw [← expect_mul_left]
    exact p.expect_congr fun _ => by ring
  unfold displacement
  simp only [he]
  simp_rw [swap_expect N.base p,swap_expect R.base p]
  simp only [expect_mul_left,expect_mul_right,lrProduct,pairing]

theorem chi_nonneg : 0 ≤ R.chi p := expect_nonneg _ fun _ => sq_nonneg _
theorem displacement_nonneg : 0 ≤ N.displacement R p :=
  expect_nonneg _ fun _ => expect_nonneg _ fun _ => sq_nonneg _

theorem moment_eq (H : ℝ) :
    H*R.chi p+N.displacement R p+H =
      p.expect (fun x => p.expect (fun u => R.lrProduct x u*(H+N.pairing p p x u))) := by
  rw [chi_formula,displacement_eq]
  simp only [mul_add,expect_add,expect_mul_right]
  ring

end Signal
end Astra
