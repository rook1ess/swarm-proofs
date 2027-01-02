module
public import Visibility.EdgeListing
public import Astra.Poisson

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Real
variable {n : ℕ} {p : Edge n → ℝ}

def point (p : Edge n → ℝ) (g : Graph n) :=
  (FiniteLaw.pi fun e => coin (p e)).weight g

def absent (g : Graph n) (p : Edge n → ℝ) := ∏ e, if g e then 1 else 1-p e

theorem point_eq (h : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (g : Graph n) :
    point p g = (∏ e ∈ used g, p e) * absent g p := by
  unfold point used absent
  rw [Finset.prod_filter,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  cases g e <;> simp [coin,clip_eq (h e).1 (h e).2]

theorem absent_upper (h : ∀ e, p e ≤ 1) (g : Graph n) :
    absent g p ≤ exp (-(∑ e, p e) + ∑ e ∈ used g, p e) := by
  rw [used,Finset.sum_filter,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro e _
    split
    · exact zero_le_one
    exact sub_nonneg.mpr (h e)
  intro e _
  cases he : g e
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero]
    linarith [add_one_le_exp (-p e)]
  simp

theorem scalar_floor {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) (1/2)) :
    exp (-x-2*x^2) ≤ 1-x := by
  have hx : 0 < 1-x := by linarith [h.2]
  apply (exp_le_exp.mpr (le_trans _ (one_sub_inv_le_log_of_pos hx))).trans_eq (exp_log hx)
  apply (mul_le_mul_iff_left₀ hx).mp
  rw [sub_mul 1,inv_mul_cancel₀ hx.ne']
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h.2)]

theorem absent_lower (h : ∀ e, p e ∈ Set.Icc (0:ℝ) (1/2)) (g : Graph n) :
    exp (-(∑ e, p e) - 2*∑ e, (p e)^2) ≤ absent g p := by
  rw [← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
  intro e _
  refine (scalar_floor (h e)).trans ?_
  split
  · exact sub_le_self _ (h e).1
  exact le_rfl

end Listing
end Visibility
