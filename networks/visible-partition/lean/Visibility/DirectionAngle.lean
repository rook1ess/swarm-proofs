module
public import Visibility.DirectionGram

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature DegreeTest Real
variable {A : Type*} [Fintype A] (M : Mother A) (R S : Hidden A)

def angle := M.amplitude R * M.amplitude S * M.gram R S
def component (k : ℕ) := M.amplitude R * M.effective R k
def normalizedR (i : A) := M.amplitude R * R.r i
def delta := 1-M.angle R S

theorem angle_self : M.angle R R = 1 := by
  rw [angle,← sq,amplitude_sq]

theorem angle_pos : 0 < M.angle R S :=
  mul_pos (mul_pos (M.amplitude_pos R) (M.amplitude_pos S)) (M.gram_pos R S)

theorem angle_series :
    HasSum (fun k => M.pairMass k * (M.component R k * M.component S k)) (M.angle R S) := by
  unfold angle
  convert (M.gram_series R S).mul_left (M.amplitude R * M.amplitude S) using 1
  funext k
  unfold component
  ring

theorem distance_series :
    HasSum (fun k => M.pairMass k * (M.component R k - M.component S k)^2)
      (2*M.delta R S) := by
  have h₁ := M.angle_series R R
  have h₂ := M.angle_series S S
  rw [angle_self] at h₁ h₂
  convert (h₁.add h₂).sub ((M.angle_series R S).mul_left 2) using 1
  · funext k
    ring
  unfold delta
  ring

theorem delta_nonneg : 0 ≤ M.delta R S := by
  have hh := M.distance_series R S
  have h : 0 ≤ 2*M.delta R S := hh.tsum_eq ▸
    (show 0 ≤ ∑' k, M.pairMass k * (M.component R k-M.component S k)^2 from
      tsum_nonneg fun _ => mul_nonneg (M.pair_nonneg _) (sq_nonneg _))
  linarith

theorem angle_le : M.angle R S ≤ 1 := sub_nonneg.mp (M.delta_nonneg R S)

theorem component_bound (k : ℕ) :
    (M.component R (k+2)-M.component S (k+2))^2 ≤
      (2/M.pairMass (k+2))*M.delta R S := by
  have H := M.distance_series R S
  have ht := (H.summable.le_tsum (k+2)
    (fun i _ => mul_nonneg (M.pair_nonneg i) (sq_nonneg _))).trans_eq H.tsum_eq
  rw [div_mul_eq_mul_div,le_div_iff₀ (M.pair_pos k),mul_comm]
  exact ht

theorem component_eq (k : ℕ) :
    M.component R k = (M.posterior k).expect (M.normalizedR R) :=
  (expect_mul_left _ _ _).symm

end Mother
end Visibility
