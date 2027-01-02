module
public import Visibility.ProductDiff
public import Visibility.SampleAverage

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Function

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    {n : ℕ} (p : FiniteLaw L)

open scoped Classical in
theorem restrict_mass (x : I ↪ Fin n) (y : I → L) :
    (FiniteLaw.pi fun _ : Fin n => p).expect (fun z => if z ∘ x = y then (1:ℝ) else 0) =
      (FiniteLaw.pi fun _ : I => p).weight y := by
  let f (i : I) (z : Labels n L) : ℝ := if z (x i) = y i then 1 else 0
  have hf (i) : OnCoords (f i) {x i} := by
    intro z w h
    unfold f
    rw [h _ (Finset.mem_singleton_self _)]
  have he (z : Labels n L) : (if z ∘ x = y then (1:ℝ) else 0) = ∏ i, f i z := by
    split
    · rename_i h
      symm
      exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [funext he,factor _ (fun i => {x i}) f _ hf]
  · apply Finset.prod_congr rfl
    intro i _
    rw [show f i = (fun z => if z (x i) = y i then (1:ℝ) else 0) from rfl,
      iid_mean p (fun l => if l = y i then (1:ℝ) else 0)]
    simp [expect]
  exact fun _ _ _ _ h => Finset.disjoint_singleton.mpr (x.injective.ne h)

theorem restrict_iid (x : I ↪ Fin n) (f : (I → L) → ℝ) :
    (FiniteLaw.pi fun _ : Fin n => p).expect (fun z => f (z ∘ x)) =
      (FiniteLaw.pi fun _ : I => p).expect f := by
  classical
  have he (z : Labels n L) : f (z ∘ x) =
      ∑ y, (if z ∘ x = y then (1:ℝ) else 0)*f y := by simp
  rw [funext he,expect_fintype_sum (FiniteLaw.pi fun _ : Fin n => p)
    (fun y z => (if z ∘ x = y then (1:ℝ) else 0)*f y)]
  exact Finset.sum_congr rfl fun i _ => by rw [expect_mul_right,restrict_mass]

end Weighted
end Visibility
