module
public import Visibility.WickVector
public import Visibility.GaussianPowers

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Equiv
variable {I X D J : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype D] [DecidableEq D] [Fintype J]
    {i j k : I} {s : Finset I}

omit [Fintype I] in
theorem swap_erase (hj : j ∈ s) (hk : k ∈ s) (f : I → ℂ) :
    (∏ l ∈ s.erase j, f l) = ∏ l ∈ s.erase k, f (swap j k l) := by
  by_cases he : j = k
  · subst k; simp
  have h₁ : k ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm he,hk⟩
  have h₂ : j ∈ s.erase k := Finset.mem_erase.mpr ⟨he,hj⟩
  rw [← Finset.mul_prod_erase _ f h₁,← Finset.mul_prod_erase _ _ h₂,swap_apply_left,
    Finset.erase_right_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  obtain ⟨hj',hh⟩ := Finset.mem_erase.mp hl
  rw [swap_apply_of_ne_of_ne hj' (Finset.mem_erase.mp hh).1]

def replaceSlots (X : Type*) (j k : I) : Equiv.Perm (I → X) :=
  (swap j k).arrowCongr (Equiv.refl X)

omit [Fintype I] [Fintype X] in
theorem replaced (x : I → X) (j k l : I) :
    replaceSlots X j k x l = x (swap j k l) := rfl

def Stable (s : Finset I) (U : (I → X) → ℂ) :=
  ∀ j ∈ s, ∀ k ∈ s, ∀ x, U (replaceSlots X j k x) = U x

variable (P : FiniteLaw J) (Z : J → ℝ) (v : X → D → ℂ)

def predicted (s : Finset I) (x : I → X) :=
  avg (iid P D) (forms Z s (v ∘ x))

omit [Fintype X] [Fintype I] in
theorem swap_prediction (hj : j ∈ s) (hk : k ∈ s) (x : I → X) :
    predicted P Z v (s.erase j) x =
      predicted P Z v (s.erase k) (replaceSlots X j k x) := by
  apply avg_congr
  intro r
  exact swap_erase hj hk (fun i => form Z (v (x i)) r)

theorem partner_sum {U : (I → X) → ℂ} (hs : Stable s U)
    (hi : i ∉ s) (hj : j ∈ s) (hk : k ∈ s) :
    (∑ x, U x * (pairing (v (x i)) (v (x j)) * predicted P Z v (s.erase j) x)) =
    ∑ x, U x * (pairing (v (x i)) (v (x k)) * predicted P Z v (s.erase k) x) := by
  apply Fintype.sum_equiv (replaceSlots X j k)
  intro x
  have h₁ : i ≠ j := fun h => hi (h.symm ▸ hj)
  have h₂ : i ≠ k := fun h => hi (h.symm ▸ hk)
  simp only [hs j hj k hk,replaced,swap_apply_right,swap_apply_of_ne_of_ne h₁ h₂]
  rw [swap_prediction P Z v hj hk]

end Quadrature
end Visibility
