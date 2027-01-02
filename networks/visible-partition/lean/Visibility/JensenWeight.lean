module
public import Visibility.LikelihoodMix

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b δ m ρ : ℝ} {x y : L → ℝ} {r : Msg L}


theorem centered (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (u : Msg L) :
    deviation x y u (quotient x y u) = jensen x y u := by
  rw [deviation_eval hx hy]
  simp [intensityKL]

theorem jensen_le (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (u : Msg L) (hm : 0 < m) :
    jensen x y u ≤ deviation x y u m := by
  rw [deviation_eval hx hy]
  exact le_add_of_nonneg_right (mul_nonneg (mix_pos hy u).le (KL_nonneg (quotient_pos hx hy u) hm))

theorem jensen_nonneg (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (u : Msg L) :
    0 ≤ jensen x y u := by
  rw [← centered hx hy]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (u.property.1 i)
    (mul_nonneg (hy i).le (KL_nonneg (div_pos (hx i) (hy i)) (quotient_pos hx hy u)))

theorem jensen_compare (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (u : Msg L)
    (hρ : 0 < ρ) (hr : ∀ i, ρ ≤ r.val i) : jensen x y u ≤ ρ⁻¹ * jensen x y r := by
  have hm := quotient_pos hx hy r
  apply (jensen_le hx hy u hm).trans
  rw [← centered hx hy r,deviation,deviation,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc ρ⁻¹]
  apply mul_le_mul_of_nonneg_right _
    (mul_nonneg (hy i).le (KL_nonneg (div_pos (hx i) (hy i)) hm))
  have hu : u.val i ≤ 1 := (Finset.single_le_sum (f := u.val)
    (fun j _ => u.property.1 j) (Finset.mem_univ i)).trans_eq u.property.2
  exact hu.trans (by rw [← div_eq_inv_mul];exact (one_le_div hρ).mpr (hr i))

def error (x y : L → ℝ) (u : Msg L) :=
  ∑ i, u.val i * (y i * trapezoid (x i / y i) (quotient x y u))

theorem error_bound (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (u : Msg L)
    (hd : 0 < d) (h₁ : ∀ i, x i/y i ∈ Set.Icc d b) (h₂ : quotient x y u ∈ Set.Icc d b)
    (hδ : ∀ i, |x i/y i - quotient x y u| ≤ δ) :
    |error x y u| ≤ (6*b/d^2*δ)*jensen x y u := by
  rw [← centered hx hy,error,deviation,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_of_nonneg (u.property.1 i),abs_of_pos (hy i),
    mul_left_comm (6*b/d^2*δ),mul_left_comm (6*b/d^2*δ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cubic_loss hd (h₁ i) h₂ (hδ i))
    (hy i).le) (u.property.1 i)

end Walk
end Visibility
