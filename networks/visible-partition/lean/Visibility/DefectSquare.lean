module
public import Visibility.DefectDistance

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Ordered
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {f g : C(Msg L,ℝ)}
  {R S : Msg L → Msg L → ℝ}

variable (M : SBM L) {d b : ℝ}

open MarkFlow
variable {Y : Type*} [Fintype Y] (W : Side L Y) {t T C : ℝ}

variable {Z : Type*} [Fintype Z] (H : Side L Z) {s z U : ℝ}

variable {r : ℝ} (hd : 0 < d) (hb : d < b) (hr : 1 < r)
  (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b)

open Visibility.Star
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {m : X → Law L}


def stability (b T U : ℝ) := 3*(1+(3*exp U*b)^2+(1+exp (T*2*b))^2)

theorem stability_pos (b T U : ℝ) : 0 < stability b T U := by
  unfold stability
  positivity

theorem defect_scalar {x y A B s n m : ℝ} (hx : 0 ≤ x) (hh : x ≤ y+A*|s|+B*n) :
    x^2 ≤ 3*(1+A^2+B^2)*(y^2+(n^2+s^2+m^2)) := by
  have h₁ : x^2 ≤ 3*(y^2+(A*|s|)^2+(B*n)^2) := by
    linarith only [pow_le_pow_left₀ hx hh 2,sq_nonneg (y-A*|s|),
      sq_nonneg (A*|s|-B*n),sq_nonneg (B*n-y)]
  rw [mul_pow,sq_abs,mul_pow] at h₁
  let V := y^2+(n^2+s^2+m^2)
  have he : y^2 ≤ V := by unfold V;exact le_add_of_nonneg_right (by positivity)
  have hs : s^2 ≤ V := by unfold V;linarith only [sq_nonneg n,sq_nonneg m,sq_nonneg y]
  have hn : n^2 ≤ V := by unfold V;linarith only [sq_nonneg s,sq_nonneg m,sq_nonneg y]
  change _ ≤ 3*(1+A^2+B^2)*V
  linarith only [h₁,he,mul_le_mul_of_nonneg_left hs (sq_nonneg A),
    mul_le_mul_of_nonneg_left hn (sq_nonneg B)]

include hb hr hw in
theorem defect_square (ht : 0 ≤ t) (ht' : t ≤ T) (x y : M.Domain)
    (hs : s ∈ Set.Icc 0 U) (hz : z ∈ Set.Icc 0 U) :
    defect M W H ht hd b r x s ^ 2 ≤
      stability b T U * (defect M W H ht hd b r y z ^ 2 +
        jointSquare H hd b r x.val y.val s z) :=
  defect_scalar (defect_positive M W H hd hb hr ht x s)
    (defect_transport M W H hd hb hr hw ht ht' x y hs hz)

theorem integral_range {a : X → ℝ} (ha : Integrable a P) (hu : ∀ i, a i ∈ Set.Icc 0 U) :
    (∫ i, a i ∂P) ∈ Set.Icc 0 U := by
  refine ⟨integral_nonneg (fun i => (hu i).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono ha (integrable_const U) (fun i => (hu i).2)

end Ordered
end Visibility
