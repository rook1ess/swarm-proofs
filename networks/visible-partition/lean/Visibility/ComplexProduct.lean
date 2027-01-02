module
public import Visibility.ComplexMean
public import Astra.Concentration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Complex Function
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] (p : I → FiniteLaw X)

theorem avg_pi (f : I → X → ℂ) :
    avg (pi p) (fun x => ∏ i, f i (x i)) = ∏ i, avg (p i) (f i) := by
  simp only [avg,FiniteLaw.pi,ofReal_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => ((p i).weight x:ℂ)*f i x)).symm

theorem avg_coord (i : I) (f : (I → X) → ℂ) :
    avg (pi p) (fun x => avg (p i) fun a => f (update x i a)) = avg (pi p) f := by
  let R := (pi p).bind fun _ => p i
  let g := fun z : (I → X) × X => f z.1
  have h : avg R g = avg R (fun z => g (exchange i z)) := by
    unfold avg
    refine Fintype.sum_equiv (exchangePerm i) _ _ fun z => ?_
    change ((((pi p).weight z.1 * (p i).weight z.2:ℝ):ℂ) * _) =
      ((((pi p).weight (update z.1 i z.2) * (p i).weight (z.1 i):ℝ):ℂ) * _)
    rw [exchange_prob]
    simp [exchangePerm,exchange]
  simp only [R,avg_bind,g,exchange,avg_const] at h
  exact h.symm

end Quadrature
end Visibility
