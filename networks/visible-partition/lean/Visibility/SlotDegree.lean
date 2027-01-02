module
public import Visibility.WickSum

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
variable {I X J : Type*} [Fintype I] [Fintype X] [DecidableEq X] [DecidableEq I]

def histogram (x : I → X) (a : X) := ∑ i, if x i = a then 1 else (0:ℕ)

omit [Fintype X] [DecidableEq I] in
theorem histogram_perm (x : I → X) (e : Equiv.Perm I) : histogram (x ∘ e) = histogram x :=
  funext fun a => Equiv.sum_comp e (fun i => if x i = a then 1 else (0:ℕ))

omit [DecidableEq I] in
theorem histogram_sum (x : I → X) : ∑ a, histogram x a = Fintype.card I := by
  simp only [histogram]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq I] in
theorem histogram_prod {A : Type*} [CommMonoid A] (x : I → X) (f : X → A) :
    (∏ i, f (x i)) = ∏ a, f a ^ histogram x a := by
  simp only [histogram,← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp

def compatible (d : X → ℕ) (x : I → X) : ℂ := if histogram x = d then 1 else 0

theorem stable_degree (d : X → ℕ) (s : Finset I) :
    Stable s (compatible (I := I) d) := by
  intro i _ j _ x
  have he : replaceSlots X i j x = x ∘ Equiv.swap i j := rfl
  rw [he,compatible,histogram_perm]
  rfl

def assignments (I : Type*) [Fintype I] [DecidableEq I] (d : X → ℕ) :=
  Finset.univ.filter fun x : I → X => histogram x = d

theorem compatible_sum (d : X → ℕ) (f : (I → X) → ℂ) :
    (∑ x, compatible d x * f x) = ∑ x ∈ assignments I d, f x := by
  simp only [assignments,Finset.sum_filter,compatible,ite_mul,one_mul,zero_mul]

end Quadrature
end Visibility
