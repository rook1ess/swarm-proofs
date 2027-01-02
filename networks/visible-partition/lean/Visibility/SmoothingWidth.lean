module
public import Visibility.RisingMoments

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


variable {a h v D : ℝ} {f₀ : X → ℝ}

def level (a h : ℝ) (f₀ : X → ℝ) (i : X) := a+h*f₀ i

theorem level_integrable (hi : Integrable f₀ P) (a h : ℝ) :
    Integrable (level a h f₀) P := (integrable_const a).add (hi.const_mul h)

theorem level_mean (hi : Integrable f₀ P) (a h : ℝ) :
    (∫ i, level a h f₀ i ∂P) = a+h*(∫ i, f₀ i ∂P) := by
  unfold level
  rw [integral_add (integrable_const _) (hi.const_mul h),integral_const,
    probReal_univ,one_smul,integral_const_mul]

theorem level_spread (hi : Integrable f₀ P) (a h : ℝ) :
    secondSpread P (level a h f₀) = h^2*secondSpread P f₀ := by
  unfold secondSpread
  rw [level_mean hi,← integral_const_mul (h^2)]
  exact integral_congr_ae (Eventually.of_forall fun i => by unfold level;ring)

theorem spread_nonneg (P : Measure X) (f₀ : X → ℝ) :
    0 ≤ secondSpread P f₀ := integral_nonneg fun _ => sq_nonneg _

theorem spread_lower (hi : Integrable f₀ P) (hv : v ≤ secondSpread P f₀) (a h : ℝ) :
    v*h^2 ≤ secondSpread P (level a h f₀) := by
  rw [level_spread hi,mul_comm v]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem mean_shift (hi : Integrable f₀ P) (he : (∫ i, f₀ i ∂P)^2 ≤ D) (a h : ℝ) :
    |(∫ i, level a h f₀ i ∂P)-a|^2 ≤ D*h^2 := by
  rw [level_mean hi,add_sub_cancel_left,sq_abs,mul_pow,mul_comm D]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

def widthCost (v D c : ℝ) := 3+(1+2*c^2*D)/v

theorem width_positive (hv : 0 < v) (hd : 0 ≤ D) (c : ℝ) : 0 < widthCost v D c := by
  unfold widthCost;positivity

theorem width_scalar {x y z c e : ℝ} (hv : 0 < v) (hd : 0 ≤ D)
    (hz : 0 ≤ z) (hh : v*h^2 ≤ x) (hs : y^2 ≤ x) (he : e^2 ≤ D*h^2)
    (hl : z ≤ y+c*e) :
    x+h^2+z^2 ≤ widthCost v D c*x := by
  have hu : h^2 ≤ x/v := (le_div_iff₀' hv).mpr hh
  have h₁ : z^2 ≤ 2*y^2+2*c^2*e^2 := by
    linarith only [sq_nonneg (y-c*e),pow_le_pow_left₀ hz hl 2]
  have h₂ := mul_le_mul_of_nonneg_left he (sq_nonneg c)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+2*c^2*D by positivity)
  rw [widthCost,add_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith only [h₁,h₂,h₃,hs]

end Ordered
end Visibility
