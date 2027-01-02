module
public import Visibility.JensenWeight

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b δ m ρ : ℝ} {x y : L → ℝ} {r : Msg L}


def corner (x y : L → ℝ) (u : Msg L) (i : L) :=
  x i * log (x i/y i) + (y i / mix y u) * (mix x u * log (x i/y i))

theorem corner_step (hy : ∀ i, 0 < y i) (x : L → ℝ) (u : Msg L) (i : L) :
    y i * trapezoid (x i/y i) (quotient x y u) = corner x y u i
      - (x i + y i * quotient x y u) * log (quotient x y u)
      - (x i - y i * quotient x y u) * 2 := by
  have hp := hy i
  have hq := mix_pos hy u
  rw [trapezoid,corner,quotient]
  field_simp

theorem error_expansion (hy : ∀ i, 0 < y i) (x : L → ℝ) (u : Msg L) :
    error x y u = (∑ i, u.val i * corner x y u i)
      - 2 * (mix x u * log (quotient x y u)) := by
  have h₁ : ∑ i, u.val i * ((x i + y i * quotient x y u) * log (quotient x y u)) =
      (mix x u + mix y u * quotient x y u) * log (quotient x y u) := by
    simp only [mix,mul_add,mul_assoc,Finset.sum_add_distrib,Finset.sum_mul,add_mul]
  have h₂ : ∑ i, u.val i * ((x i - y i * quotient x y u) * 2) =
      (mix x u - mix y u * quotient x y u) * 2 := by
    simp only [mix,mul_sub,mul_assoc,Finset.sum_sub_distrib,Finset.sum_mul,sub_mul]
  unfold error
  simp_rw [corner_step hy x u, mul_sub (u.val _) (corner x y u _ - _) _]
  rw [Finset.sum_sub_distrib,h₂]
  simp_rw [mul_sub (u.val _) (corner x y u _) _]
  rw [Finset.sum_sub_distrib,h₁,mul_comm (mix y u),quotient_mass hy]
  ring

end Walk
end Visibility
