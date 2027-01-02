module
public import Visibility.AngleDiscount

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Mother
open Listing Quadrature Real
variable {A : Type*} [Fintype A] {M : Mother A} {n : ℕ} {D v : ℝ}

def reduceSignal (hs : M.Strong) (D : ℝ) (n : ℕ) (R : Hidden A) : Hidden A :=
  if hv : M.discount D n ∈ Set.Ioc (0:ℝ) (1/2) then
    attenuate hs R (show M.discount D n ∈ Set.Icc (0:ℝ) 1 from ⟨hv.1.le,by linarith [hv.2]⟩)
  else original hs R

theorem reduction_small (hs : M.Strong) (D : ℝ) (n : ℕ) (R : Hidden A) :
    (reduceSignal hs D n R).a ≤ 1/4 := by
  rw [reduceSignal]
  split
  · exact attenuate_small _ _ _
  rw [original_a]
  exact M.amplitude_small R hs

theorem reduction_range (hs : M.Strong) (D : ℝ) (n : ℕ) (R : Hidden A) :
    2*(reduceSignal hs D n R).a ∈ Set.Ico (0:ℝ) 1 := by
  constructor <;> linarith [(reduceSignal hs D n R).range.1,reduction_small hs D n R]

theorem geometric_ratio {a b : ℝ} (ha : a ≤ 1/4) (hb : b ≤ 1/4)
    (R S : Hidden A) (hv : v ∈ Set.Ioc (0:ℝ) (1/2)) :
    geomBound a b (M.upperRatio R S v) ≤ 8/(M.delta R S+v) := by
  have h₁ : 0 < 1-2*a := by linarith
  have h₂ : 0 < 1-2*b := by linarith
  have h₃ := add_pos_of_nonneg_of_pos (M.delta_nonneg R S) hv.1
  have hh : 1/(1-2*a)/(1-2*b) ≤ 4 := by
    rw [div_le_iff₀ h₂,div_le_iff₀ h₁]
    nlinarith [mul_le_mul (show (1/2:ℝ) ≤ 1-2*b by linarith)
      (show (1/2:ℝ) ≤ 1-2*a by linarith) (by norm_num) h₂.le]
  rw [geomBound,upperRatio,sub_sub_cancel]
  exact (div_le_div_of_nonneg_right hh (half_pos h₃).le).trans_eq (by field_simp;norm_num)

def mixedCost (M : Mother A) (D : ℝ) := expense D (biasCap D) (M.edgeCap D)*8

theorem mixedCost_pos (M : Mother A) (D : ℝ) : 0 < M.mixedCost D :=
  mul_pos (expense_pos _ _ _) (by norm_num)

theorem density_cross (h : M.Large D n) (ha : M.ample D n) (hs : M.Strong)
    (hd : M.discount D n ∈ Set.Ioc (0:ℝ) (1/2)) (R S : Hidden A) :
    NoFinest.dot (M.parent.law n 1) (M.density D (reduceSignal hs D n R) n)
      (M.density D (reduceSignal hs D n S) n) ≤ M.mixedCost D/(M.delta R S+M.discount D n) := by
  have he : M.OverlapBound (M.typical D n) (reduceSignal hs D n R) (reduceSignal hs D n S)
      (M.upperRatio R S (M.discount D n)) := by
    rw [reduceSignal,reduceSignal,dite_eq_left hd,dite_eq_left hd]
    exact discounted h ha hs hd R S
  apply (guarded_cross h (valid_typical h ha) (reduction_range hs D n R)
    (reduction_range hs D n S) (M.upper_valid R S hd) he).trans
  rw [mixedCost,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (geometric_ratio (reduction_small hs D n R) (reduction_small hs D n S) R S hd)
    (expense_pos _ _ _).le

end Mother
end Visibility
