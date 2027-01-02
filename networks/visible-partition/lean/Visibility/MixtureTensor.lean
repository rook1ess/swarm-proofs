module
public import Visibility.SupremumBP

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

/-- A column kernel with a common lower component. -/
structure Mixer (L : Type*) [Fintype L] (a : ℝ) where
  common : L → ℝ
  rest : L → L → ℝ
  nonneg : ∀ i, 0 ≤ common i
  valid : ∀ i j, 0 ≤ rest i j
  mass : ∑ i, common i = a
  column : ∀ j, ∑ i, rest i j = 1-a

namespace Mixer
variable {a : ℝ} (P : Mixer L a)

theorem project (x : ℝ) (y : L → ℝ) :
    (∑ i, |P.common i*x+∑ j, P.rest i j*y j|) ≤ a*|x|+(1-a)*∑ j, |y j| := by
  have h (i) : |P.common i*x+∑ j, P.rest i j*y j| ≤
      P.common i*|x|+∑ j, P.rest i j*|y j| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (P.nonneg i)]
    apply add_le_add le_rfl
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => by rw [abs_mul,abs_of_nonneg (P.valid i j)]
  apply (Finset.sum_le_sum fun i _ => h i).trans_eq
  rw [Finset.sum_add_distrib,← Finset.sum_mul,P.mass,Finset.sum_comm]
  simp only [← Finset.sum_mul,P.column,Finset.mul_sum]

def output (hd : 0 < d) (g : L → ℝ) (i : L) : C(Msg L,ℝ) :=
  P.common i • (1 : C(Msg L,ℝ)) + ∑ j, P.rest i j • factor hd g j

def partialTest {m : ℕ} (hd : 0 < d) (g : L → ℝ) (x : Fin k → L) (y : Fin m → L) :=
  atom hd g y * ∏ i, P.output hd g (x i)

def mixed (D : Dual L) (hd : 0 < d) (g : L → ℝ) (k m : ℕ) :=
  ∑ x : Fin k → L, ∑ y : Fin m → L, |D (P.partialTest hd g x y)|

theorem add_input {m : ℕ} (hd : 0 < d) (g : L → ℝ) (x : Fin k → L) (y : Fin m → L) (j : L) :
    P.partialTest hd g x (Fin.cons (α := fun _ => L) j y) =
      P.partialTest hd g x y * factor hd g j := by
  rw [partialTest,partialTest,atom_product,atom_product,Fin.prod_univ_succ]
  simp only [Fin.cons_succ,Fin.cons_zero]
  ring

theorem add_output {m : ℕ} (hd : 0 < d) (g : L → ℝ) (x : Fin k → L) (y : Fin m → L) (i : L) :
    P.partialTest hd g (Fin.cons (α := fun _ => L) i x) y =
      P.common i • P.partialTest hd g x y +
      ∑ j, P.rest i j • P.partialTest hd g x (Fin.cons (α := fun _ => L) j y) := by
  rw [partialTest,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,P.add_input]
  rw [mul_comm (P.output ..),← mul_assoc]
  change P.partialTest hd g x y * P.output hd g i = _
  rw [output,mul_add,mul_smul_comm,mul_one,Finset.mul_sum]
  simp only [mul_smul_comm]

theorem mixed_zero (D : Dual L) (hd : 0 < d) (g : L → ℝ) (m : ℕ) :
    P.mixed D hd g 0 m = sheet D hd g m := by
  simp [mixed,partialTest,sheet]

end Mixer
end ReplicaMetric
end Visibility
