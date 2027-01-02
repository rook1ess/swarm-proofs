module
public import Visibility.SplitProbe

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open BoundedContinuousFunction

attribute [local instance] operatorTopology operatorRational operatorTower operatorComm
variable {O : Type*} [Fintype O] (A : Side X O) {c : ℝ}

variable {T : Type*} [Fintype T] (U : Side X T) {a z s t : ℝ}

def width (a z s : ℝ) :=
  observed P U A a A.info (z+s) - observed P U A a A.info (z-s)

def partialWidth (a c z s : ℝ) :=
  branch P W V U (objective W) a (z*(1-c)) (z*c+s*c) -
    branch P W V U (objective W) a (z*(1-c)) (z*c-s*c)

theorem width_bounds (h : Part W V A c) (ha : 0 ≤ a) (hs : 0 < s) (hz : s ≤ z) :
    0 ≤ partialWidth P W V U a c z s ∧
      c*partialWidth P W V U a c z s ≤ width P A U a z s := by
  have hc := h.pos.le
  have hd := sub_nonneg.mpr h.small
  have he := hs.le.trans hz
  have hl := sub_nonneg.mpr hz
  have hu := add_nonneg he hs.le
  have hp := branch_first P W V U ha (mul_nonneg hu hc) (mul_nonneg he hd)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs.le) hd)
  have hm := branch_first P W V U ha (mul_nonneg hl hc) (mul_nonneg hl hd)
    (mul_le_mul_of_nonneg_right (sub_le_self _ hs.le) hd)
  rw [branch_trace P W V A U h] at hp hm
  have hh := trace_order P V A U ha hl (show z-s ≤ z+s by linarith)
  rw [width,← trace_info,← trace_info,trace_split P W V A U h,trace_split P W V A U h]
  rw [partialWidth,← add_mul,← sub_mul]
  refine ⟨sub_nonneg.mpr (branch_second P W V U ha (mul_nonneg he hd) (mul_nonneg hl hc)
    (mul_le_mul_of_nonneg_right (by linarith) hc)),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hp hc,mul_le_mul_of_nonneg_left hm hc,
    mul_le_mul_of_nonneg_left hh hd]

def windowRate (a s L : ℝ) := L^2 + (s+L)/(a*s^2)

theorem partial_rate {x y : ℝ} (ha : 0 < a) (hs : 0 < s) (hc : 0 < c) (hc' : c ≤ 1)
    (hx : 0 ≤ x) (h : c*x ≤ y) :
    windowRate a (s*c) x ≤ c⁻¹^3*windowRate a s y := by
  have h₁ : c^3*x^2 ≤ y^2 := by
    apply le_trans _ (pow_le_pow_left₀ (mul_nonneg hc.le hx) h 2)
    rw [mul_pow,pow_succ c 2]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hc') (sq_nonneg _)
  have h₂ : c*(s*c+x) ≤ s+y := by
    rw [mul_add,mul_left_comm]
    exact add_le_add (mul_le_of_le_one_right hs.le ((mul_le_of_le_one_left hc.le hc').trans hc')) h
  rw [inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),windowRate,windowRate,add_mul]
  apply add_le_add ((mul_comm _ _).le.trans h₁)
  rw [show (s*c+x)/(a*(s*c)^2)*c^3 = c*(s*c+x)/(a*s^2) by field_simp]
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end MarkFlow
end Visibility
