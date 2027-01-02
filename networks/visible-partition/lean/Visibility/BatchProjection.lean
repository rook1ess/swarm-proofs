module
public import Visibility.GatedBudget

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

variable {A : Side (Labels n L) Y} {R : Side (Labels n L) Z}

omit [Fintype L] in
theorem GramBound.cross_le (h : GramBound A C) (x : Labels n L) (a : L) (i : Fin n) :
    cross A x (edits x a i) (edits x a i) ≤ C+1 := by
  let u : Fin n → ℝ := fun j => if i=j then 1 else 0
  have hv := h x a u
  have he : weighted A x (edits x a) u = shift A x (edits x a i) := by
    funext y
    simp [weighted,u]
  have hx : ∑ j, u j ^ 2 = 1 := by simp [u,ite_pow]
  rw [he,var,shift_cov,hx,mul_one] at hv
  exact sub_le_iff_le_add.mp hv

def attachCost (C D : ℝ) := C+(C+1)*D

theorem attach_nonneg (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 ≤ attachCost C D := by
  unfold attachCost;positivity

omit [Fintype L] in
theorem GramBound.attach (h : GramBound A C) (g : Edits R D) (hd : 0 ≤ D) :
    GramBound (A.append R) (attachCost C D) :=
  h.append g hd h.cross_le

def threeFactor (C D : ℝ) := 1+2*attachCost (attachCost (attachCost C D) D) D

theorem threeFactor_pos (hc : 0 ≤ C) (hd : 0 ≤ D) : 0 < threeFactor C D := by
  unfold threeFactor attachCost;positivity

theorem both_projection (M : SBM L) {m : ℕ} (h : GramBound A C) (hc : 0 ≤ C)
    (h₁ : Edits (copies R m) D) (h₂ : Edits (copies R k) D) (hd : 0 ≤ D) :
    let F := later A R m
    let E := later F R k
    VarianceBound (M.iid n) E (threeFactor C D) ∧
      VarianceBound (M.iid n) (later E R k) (threeFactor C D) := by
  have hg := (h.attach h₁ hd).attach h₂ hd
  have hp := attach_nonneg (attach_nonneg hc hd) hd
  have he : attachCost (attachCost C D) D ≤ attachCost (attachCost (attachCost C D) D) D :=
    le_add_of_nonneg_right (mul_nonneg (add_nonneg hp zero_le_one) hd)
  exact ⟨GramBound.result M hg hp he, (hg.attach h₂ hd).output M (attach_nonneg hp hd)⟩

end MarkFlow
end Visibility
