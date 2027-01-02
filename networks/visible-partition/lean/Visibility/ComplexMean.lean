module
public import Astra.FiniteLaw
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Complex
variable {I J : Type*} [Fintype I] [Fintype J] (P : FiniteLaw I)

def avg (f : I → ℂ) := ∑ i, (P.weight i:ℂ)*f i

theorem avg_congr {f g : I → ℂ} (h : ∀ i, f i = g i) : avg P f = avg P g :=
  congrArg (avg P) (funext h)

theorem avg_real (f : I → ℝ) : avg P (fun i => (f i:ℂ)) = P.expect f := by
  simp only [avg,expect,ofReal_sum,ofReal_mul]

theorem avg_const (a : ℂ) : avg P (fun _ => a) = a := by
  rw [avg,← Finset.sum_mul,← ofReal_sum,P.total,ofReal_one,one_mul]

theorem avg_mul (a : ℂ) (f : I → ℂ) : avg P (fun i => a*f i) = a*avg P f := by
  simp only [avg,Finset.mul_sum,mul_left_comm]

theorem avg_mul_right (f : I → ℂ) (a : ℂ) :
    avg P (fun i => f i*a) = avg P f*a := by
  simp only [avg,Finset.sum_mul,mul_assoc]

theorem avg_add (f g : I → ℂ) :
    avg P (fun i => f i+g i) = avg P f + avg P g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (f g : I → ℂ) :
    avg P (fun i => f i-g i) = avg P f - avg P g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_sum {A : Type*} (s : Finset A) (f : A → I → ℂ) :
    avg P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg P (f i) := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_swap (Q : FiniteLaw J) (f : I → J → ℂ) :
    avg P (fun i => avg Q (f i)) = avg Q (fun j => avg P fun i => f i j) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_norm (f : I → ℂ) : ‖avg P f‖ ≤ P.expect (fun i => ‖f i‖) := by
  apply (norm_sum_le _ _).trans_eq
  exact Finset.sum_congr rfl fun i _ => by
    simp only [norm_mul,norm_real,Real.norm_of_nonneg (P.nonneg i)]

theorem avg_bind (K : I → FiniteLaw J) (f : I × J → ℂ) :
    avg (P.bind K) f = avg P fun i => avg (K i) fun j => f (i,j) := by
  simp only [avg,Fintype.sum_prod_type,FiniteLaw.bind,ofReal_mul,mul_assoc,Finset.mul_sum]

/-- Identities of a standard Gaussian only up to the required finite order. -/
structure NormalMoments (Z : I → ℝ) (N : ℕ) : Prop where
  mean : P.expect Z = 0
  succ : ∀ k, k+1 ≤ N → P.expect (fun i => Z i ^ (k+2)) =
    ((k:ℝ)+1)*P.expect (fun i => Z i ^ k)

end Quadrature
end Visibility
