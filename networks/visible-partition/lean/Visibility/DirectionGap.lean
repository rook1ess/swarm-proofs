module
public import Visibility.DirectionSeparates

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] {M : Mother A} {R S : Hidden A} {C D : ℝ}

theorem anchored {j : A} (hj : R.r j = S.r j)
    (h : (M.normalizedR R j-M.normalizedR S j)^2 ≤ C) :
    (M.amplitude R-M.amplitude S)^2 ≤ 4*C := by
  rw [normalizedR,normalizedR,← hj,← sub_mul,mul_pow] at h
  have hl : 1/4 ≤ R.r j^2 := by nlinarith [(R.valid j).1]
  linarith only [h,mul_le_mul_of_nonneg_left hl (sq_nonneg (M.amplitude R-M.amplitude S))]

theorem component_distance (i : A)
    (h : (M.normalizedR R i-M.normalizedR S i)^2 ≤ C)
    (hv : (M.amplitude R-M.amplitude S)^2 ≤ 4*C) :
    (M.amplitude R*(R.r i-S.r i))^2 ≤ 10*C := by
  have hu : (S.r i)^2 ≤ 1 := by nlinarith [(S.valid i).zero,(S.valid i).one]
  have he : ((M.amplitude R-M.amplitude S)*S.r i)^2 ≤ 4*C := by
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) hu).trans hv
  have hh : M.amplitude R*(R.r i-S.r i) = M.normalizedR R i-M.normalizedR S i -
      (M.amplitude R-M.amplitude S)*S.r i := by unfold normalizedR;ring
  rw [hh]
  linarith only [h,he,sq_nonneg (M.normalizedR R i-M.normalizedR S i +
    (M.amplitude R-M.amplitude S)*S.r i)]

theorem direction_gap (hw : Function.Injective M.w) (hd : ∀ i, M.w i ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R S : Hidden A) (j : A), R.r j = S.r j →
      ∀ i, |R.r i-S.r i|^2 ≤ K*M.delta R S := by
  obtain ⟨C,hC,h⟩ := uniform_measured hw
  obtain ⟨x⟩ := M.parent.inhabited
  have hD := (M.pos x).trans_le (hd x)
  refine ⟨D^2*(10*C),by positivity,fun R S j hj i => ?_⟩
  have he := component_distance i (h R S i) (anchored hj (h R S j))
  rw [sq_abs]
  have ha := pow_le_pow_left₀ zero_le_one (amplitude_lower hd R) 2
  rw [one_pow] at ha
  refine (le_mul_of_one_le_left (sq_nonneg _) ha).trans ?_
  rw [mul_pow,mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg D)).trans_eq (by ring)

end Mother
end Visibility
