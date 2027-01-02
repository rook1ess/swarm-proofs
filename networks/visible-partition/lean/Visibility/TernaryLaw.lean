module
public import Visibility.ComplexMean
public import Astra.Graph

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
abbrev Spin := Option Bool

def sign : Spin → ℝ
  | none => 0
  | some b => if b then 1 else -1

def ternary (r : ℝ) : FiniteLaw Spin where
  weight i := if i.isSome then clip r/2 else 1-clip r
  nonneg i := by
    have h : clip r ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have h' : 0 ≤ clip r := le_max_left _ _
    split
    · positivity
    exact sub_nonneg.mpr h
  total := by simp [Fintype.sum_option];ring

def twins (r s : ℝ) := (ternary r).bind (fun _ => ternary s)

def active (r : ℝ) := r ∈ Set.Icc (4/5:ℝ) (9/10)
variable {r s : ℝ}

theorem active.zero (hr : active r) : 0 ≤ r := le_trans (by norm_num) hr.1
theorem active.one (hr : active r) : r ≤ 1 := le_trans hr.2 (by norm_num)

theorem active.joint (hr : active r) (hs : active s) : r*s ∈ Set.Icc (1/2:ℝ) 1 := by
  constructor
  · exact le_trans (by norm_num : (1/2:ℝ) ≤ 4/5*(4/5))
      (mul_le_mul hr.1 hs.1 (by norm_num) hr.zero)
  exact (mul_le_of_le_one_left hs.zero hr.one).trans hs.one

theorem active.pos (hr : active r) (i : Spin) : 0 < (ternary r).weight i := by
  simp only [ternary,clip_eq hr.zero hr.one]
  split <;> linarith [hr.1,hr.2]

theorem ternary_mean (hr : active r) (f : Spin → ℝ) :
    (ternary r).expect f = (1-r)*f none+r/2*(f (some true)+f (some false)) := by
  simp [expect,ternary,Fintype.sum_option,clip_eq hr.zero hr.one]
  ring

theorem twins_mean (hr : active r) (hs : active s) (f : Spin × Spin → ℝ) :
    (twins r s).expect f =
      (1-r)*((1-s)*f (none,none) + s/2*(f (none,some true)+f (none,some false))) +
      (r/2*(1-s))*(f (some true,none)+f (some false,none)) +
      r*s/4*((f (some true,some true)+f (some true,some false))+
        (f (some false,some false)+f (some false,some true))) := by
  rw [twins,expect_bind,ternary_mean hr]
  simp only [ternary_mean hs]
  ring

theorem sign_mean (hr : active r) : (ternary r).expect sign = 0 := by
  rw [ternary_mean hr]
  norm_num [sign]

theorem sign_centered (hr : active r) : avg (ternary r) (fun i => (sign i:ℂ)) = 0 := by
  rw [avg_real,sign_mean hr,Complex.ofReal_zero]

theorem sign_small (i : Spin) : sign i ^ 2 ≤ 1 := by
  rcases i with _|b
  · norm_num [sign]
  cases b <;> norm_num [sign]

end Quadrature
end Visibility
