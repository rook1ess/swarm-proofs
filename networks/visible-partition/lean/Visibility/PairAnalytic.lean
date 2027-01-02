module
public import Visibility.EntropyPower

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

open MeasureTheory
variable (D E : Dual L) (M : SBM L) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)

def pairCost (d b r : ℝ) :=
  ((1+|b*(log b-1)| * (1+tailRate d b r)) + 2*b*(1-tailRate d b r)⁻¹)/d^2

theorem tail_nonneg (hd : 0 < d) (hb : d ≤ b) (r : ℝ) : 0 ≤ tailRate d b r :=
  mul_nonneg (sub_nonneg.mpr ((div_le_one (hd.trans_le hb)).mpr hb)) (sq_nonneg _)

theorem cost_nonneg (hd : 0 < d) (hb : d ≤ b) (hs : tailRate d b r < 1) :
    0 ≤ pairCost d b r := by
  have h := tail_nonneg hd hb r
  have he := sub_pos.mpr hs
  have hp := hd.trans_le hb
  unfold pairCost;positivity

include hd hb hr
theorem log_tail (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : tailRate d b r < 1) :
    |pair D E (entropyPair M-affinePair M b)| ≤
    (2*b*prefactor D E hd b r)*(1-tailRate d b r)⁻¹ := by
  have he := (oscillation_sum M hd hb hw).map (pair D E) (pair D E).continuous
  have hv := tail_nonneg hd hb r
  rw [← Real.norm_eq_abs]
  apply he.norm_le_of_bounded ((hasSum_geometric_of_lt_one hv hs).mul_left _)
  intro k
  simp only [Function.comp_apply,oscillation,map_smul,map_sub,smul_eq_mul,Real.norm_eq_abs]
  exact remainder_abs hv hs.le (moment_power D E M hd hb hr hw _)
    (moment_power D E M hd hb hr hw _) (prefactor_nonneg D E hd hb hr) (hd.le.trans hb)

theorem affine_bound (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) :
    |pair D E (affinePair M b)| ≤
      (1+|b*(log b-1)| * (1+tailRate d b r))*prefactor D E hd b r := by
  have h₀ := moment_power D E M hd hb hr hw 0
  have h₁ := moment_power D E M hd hb hr hw 1
  rw [pow_zero,pow_zero,mul_one] at h₀
  rw [pow_one,pow_one] at h₁
  rw [affinePair,map_add,map_smul,map_sub,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply (add_le_add h₀ (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add h₀ h₁)) (abs_nonneg (b*(log b-1))))).trans_eq
  ring

theorem pair_bound (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) (hs : tailRate d b r < 1) :
    |pair D E (entropyPair M)| ≤ pairCost d b r*radius D hd b r*radius E hd b r := by
  have h := log_tail D E M hd hb hr hw hs
  rw [map_sub] at h
  have he := abs_sub_le (pair D E (entropyPair M)) (pair D E (affinePair M b)) 0
  rw [sub_zero,sub_zero] at he
  apply he.trans
  apply (add_le_add h (affine_bound D E M hd hb hr hw)).trans_eq
  unfold pairCost prefactor
  ring

end ReplicaMetric
end Visibility
