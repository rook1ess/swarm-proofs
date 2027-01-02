module
public import Visibility.EdgeDrift
public import Visibility.PinCost

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Drift
open Astra.Binary

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

def cell (p q : Obs I → ℝ) (A B : I → Obs I → ℝ) (g : Obs I) (i : I) :=
  let z := fun y => p y / q y
  if g i then 0 else
    A i (toggle i g) * (Real.log (z (toggle i g)) - Real.log (z g)) -
    B i (toggle i g) * (z (toggle i g) - z g)

theorem sum_flips (A : I → Obs I → ℝ) (f : Obs I → ℝ) :
    ∑ g, (∑ i, flow (A i) g i) * f g =
    ∑ g, ∑ i : I, if g i then 0 else A i (toggle i g) * (f (toggle i g) - f g) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Obs I)))]
  exact Finset.sum_congr rfl fun i _ => sum_flow (A i) f i

theorem kl_changes {p q : ℝ → Obs I → ℝ} {A B : I → Obs I → ℝ} {s : ℝ}
    (h : Changes p A s) (k : Changes q B s)
    (hp : ∀ g, 0 < p s g) (hq : ∀ g, 0 < q s g) :
    HasDerivAt (fun r => kl (p r) (q r)) (∑ g, ∑ i, cell (p s) (q s) A B g i) s := by
  let z := fun g => p s g / q s g
  let a := fun g => Λ (z g) - z g * Real.log (z g)
  let b := fun g => Real.log (z g)
  have hd : HasDerivAt (fun r => kl (p r) (q r))
      (∑ g, ((∑ i, flow (B i) g i) * a g + (∑ i, flow (A i) g i) * b g)) s :=
    HasDerivAt.fun_sum (A := fun g r => q r g * Λ (p r g / q r g))
      (fun g _ => deriv_cell (k g) (h g) (hq g) (deriv_Λ (div_pos (hp g) (hq g))))
  convert hd using 1
  rw [Finset.sum_add_distrib,sum_flips,sum_flips]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  cases he : g i <;> simp only [cell,he,Bool.false_eq_true,↓reduceIte,a,b,z,Λ] <;> ring

theorem kl_weights {P Q : FiniteLaw (Obs I)} (hq : ∀ g, 0 < Q.weight g) :
    kl P.weight Q.weight = Pin.KL P Q := by
  unfold kl perspective Pin.KL expect
  have he (g) : Q.weight g * Λ (P.weight g / Q.weight g) =
      P.weight g * Real.log (P.weight g / Q.weight g) - P.weight g + Q.weight g := by
    rw [Λ,mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ (hq g).ne',mul_one]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,P.total,Q.total,sub_add_cancel]

end Drift
end Visibility
