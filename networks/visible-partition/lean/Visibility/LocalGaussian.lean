module
public import Visibility.HuberLoss

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Huber
open Real
variable {I X : Type*} [Fintype I] [Fintype X] {R A B D t h ε : ℝ}

/-- Isotropic features on a finite sample space. Zero columns are allowed. -/
structure Features (P : FiniteLaw X) (F : X → I → ℝ) : Prop where
  centered : ∀ i, P.expect (fun x => F x i) = 0
  diagonal : ∀ i, P.expect (fun x => F x i ^ 2) ≤ 1
  orthogonal : ∀ i j, i ≠ j → P.expect (fun x => F x i*F x j) = 0

variable {P : FiniteLaw X} {F : X → I → ℝ}

theorem Features.mean (h : Features P F) (z : I → ℝ) :
    P.expect (fun x => dot z (F x)) = 0 := by
  simp only [dot,expect_sum,expect_mul_left,h.centered,mul_zero,Finset.sum_const_zero]

theorem Features.second (h : Features P F) (z : I → ℝ) :
    P.expect (fun x => dot z (F x)^2) ≤ normSq z := by
  have he (x) : dot z (F x)^2 =
      ∑ i, ∑ j, (z i*z j)*(F x i*F x j) := by
    rw [dot,sq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum];exact Finset.sum_congr rfl fun j _ => by ring
  simp only [he,expect_sum,expect_mul_left]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (h.diagonal i)
  · intro j _ hji
    rw [h.orthogonal _ _ hji.symm,mul_zero]
  · simp

theorem local_exp {x : ℝ} (_hB : 1 < B) (hx : |x| ≤ min 1 (B-1)) :
    exp x ≤ 1+x+B*x^2/2 := by
  have hx' := le_min_iff.mp hx
  have hh := (abs_le.mp (Real.exp_bound hx'.1 (n := 3) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hu := mul_le_mul_of_nonneg_right hx'.2 (sq_nonneg x)
  have he : |x|^3 = |x| * x^2 := by rw [pow_succ,sq_abs,mul_comm]
  rw [he] at hh
  linarith only [hh,hu,mul_nonneg (abs_nonneg x) (sq_nonneg x)]

theorem Features.mgf (h : Features P F) (hB : 1 < B) {z : I → ℝ}
    (hz : ∀ x, |dot z (F x)| ≤ min 1 (B-1)) :
    P.expect (fun x => exp (dot z (F x))) ≤ exp (B*normSq z/2) := by
  apply (expect_mono P fun x => local_exp hB (hz x)).trans
  rw [expect_add,expect_add,expect_const,h.mean,add_zero,expect_div,expect_mul_left,add_comm]
  apply le_trans _ (add_one_le_exp _)
  have hb := zero_lt_one.trans hB
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.second z) hb.le) two_pos.le) le_rfl

theorem size_bound (F : X → I → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, (∑ i, |F x i|) ≤ D ∧ normSq (F x) ≤ D := by
  obtain ⟨d,hd⟩ := (Set.finite_range (fun x => (∑ i, |F x i|)+normSq (F x))).bddAbove
  refine ⟨max 1 d,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun x => ?_⟩
  have h := (hd (Set.mem_range_self x)).trans (le_max_right 1 d)
  exact ⟨(le_add_of_nonneg_right (show 0 ≤ normSq (F x) from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h,
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans h⟩

end Huber
end Visibility
