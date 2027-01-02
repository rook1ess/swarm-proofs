module
public import Visibility.AmplitudeChange
public import Visibility.TypicalAngle

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A} {n m : ℕ} {D : ℝ} {d : Profile n}

theorem raw_overlap (h : M.Large D n) (ha : M.ample D n) (hs : M.Strong)
    (ht : M.typical D n m d) (R S : Hidden A) :
    M.amplitude R*M.amplitude S * Quadrature.overlap d (M.localRates R n d) (M.localRates S n d)
      ≤ 2*m*(M.angle R S+M.discount D n/2) := by
  have hp := M.amplitude_pos R
  have hq := M.amplitude_pos S
  have hh : M.amplitude R*M.amplitude S ≤ 1 := by
    nlinarith [M.amplitude_small R hs,M.amplitude_small S hs]
  have h₁ := mul_le_mul_of_nonneg_left (typical_angle ht R S) (mul_pos hp hq).le
  have h₂ := mul_le_mul_of_nonneg_right hh (mul_nonneg (tol_pos D).le (sqrt_nonneg (n:ℝ)))
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp (typical_count ht)).1
    (M.angle_pos R S).le
  have h₄ := mul_le_mul_of_nonneg_right (M.angle_le R S)
    (mul_nonneg (tol_pos D).le (sqrt_nonneg (n:ℝ)))
  unfold angle at *
  linarith only [h₁,h₂,h₃,h₄,discount_pays h ha ht]

def upperRatio (M : Mother A) (R S : Hidden A) (v : ℝ) :=
  1-(M.delta R S+v)/2

theorem upper_valid (M : Mother A) (R S : Hidden A) {v : ℝ} (hv : v ∈ Set.Ioc (0:ℝ) (1/2)) :
    M.upperRatio R S v ∈ Set.Ico (0:ℝ) 1 := by
  have hd : M.delta R S ≤ 1 := sub_le_self _ (M.angle_pos _ _).le
  unfold upperRatio
  constructor <;> linarith [hd,hv.1,hv.2,M.delta_nonneg R S]

theorem shrink_ratio (M : Mother A) (R S : Hidden A) {v : ℝ} (hv : v ∈ Set.Ioc (0:ℝ) (1/2)) :
    (1-v)^2 * (M.angle R S + v/2) ≤ M.upperRatio R S v := by
  have hh : (1-v)^2 ≤ 1-v := by nlinarith [hv.1,hv.2]
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ M.angle R S + v/2 by
    linarith [M.angle_pos R S,hv.1])).trans
  have hx := mul_nonneg (M.delta_nonneg R S) (sub_nonneg.mpr hv.2)
  unfold upperRatio delta at *
  linarith only [hx,sq_nonneg v]

theorem discounted (h : M.Large D n) (ha : M.ample D n) (hs : M.Strong)
    (hd : M.discount D n ∈ Set.Ioc (0:ℝ) (1/2)) (R S : Hidden A) :
    M.OverlapBound (M.typical D n)
      (attenuate hs R (show M.discount D n ∈ Set.Icc (0:ℝ) 1 from ⟨hd.1.le,by linarith [hd.2]⟩))
      (attenuate hs S (show M.discount D n ∈ Set.Icc (0:ℝ) 1 from ⟨hd.1.le,by linarith [hd.2]⟩))
      (M.upperRatio R S (M.discount D n)) := by
  intro m d _ ht
  change ((1-M.discount D n)*M.amplitude R)*((1-M.discount D n)*M.amplitude S)*
    Quadrature.overlap d (M.localRates R n d) (M.localRates S n d) ≤ _
  have h₁ := mul_le_mul_of_nonneg_left (raw_overlap h ha hs ht R S) (sq_nonneg (1-M.discount D n))
  have h₂ := mul_le_mul_of_nonneg_left (M.shrink_ratio R S hd) (show 0 ≤ 2*(m:ℝ) by positivity)
  linarith only [h₁,h₂]

end Mother
end Visibility
