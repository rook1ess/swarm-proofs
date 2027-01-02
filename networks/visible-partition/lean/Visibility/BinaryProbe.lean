module
public import Visibility.QuadraticProbe

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L] (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (D : Dual L) {δ s : ℝ}

open MeasureTheory

def offset (s : ℝ) (g : L → ℝ) (a : L) := 1+s*(1-g a)

structure Admissible (d b s : ℝ) (g : L → ℝ) : Prop where
  hd : 0 < d
  hs : 0 < s
  hg : Box d b g
  ho : Box d b (offset s g)

def twoWay (s x : ℝ) (hs : 0 < s) (hx : 0 < x) (ho : 0 < 1+s*(1-x)) : FiniteLaw Bool where
  weight y := if y then s/(1+s)*x else 1/(1+s)*(1+s*(1-x))
  nonneg y := by split <;> positivity
  total := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true,↓reduceIte]
    field_simp;ring

def binarySide (h : Admissible d b s g) : Side L Bool where
  kernel a := twoWay s (g a) h.hs (h.hd.trans_le (h.hg a).1) (h.hd.trans_le (h.ho a).1)
  base := twoWay s 1 h.hs one_pos (by simp)
  positive a y := by
    have hv := h.hd.trans_le (h.hg a).1
    have hp := h.hs
    have hl : 0 < 1+s*(1-g a) := h.hd.trans_le (h.ho a).1
    cases y <;> simp [twoWay] <;> positivity
  full y := by
    have hp := h.hs
    cases y <;> simp [twoWay] <;> positivity

omit [Fintype L] [DecidableEq L] in
theorem binary_weight (h : Admissible d b s g) (a : L) (y : Bool) :
    ((binarySide h).kernel a).weight y =
      (binarySide h).base.weight y*(if y then g a else offset s g a) := by
  cases y <;> simp [binarySide,twoWay,offset]

omit [DecidableEq L] in
theorem binary_ratio (h : Admissible d b s g) (u : Msg L) (y : Bool) :
    (binarySide h).ratio y u = if y then linearTest g u else linearTest (offset s g) u := by
  rw [Side.ratio,div_eq_iff ((binarySide h).full y).ne',Side.weight]
  cases y <;> simp only [linearTest,binary_weight,Bool.false_eq_true,↓reduceIte,
    Finset.sum_mul] <;> exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq L] in
theorem binary_cost (h : Admissible d b s g) (u : Msg L) :
    (1+s)*(binarySide h).cost u = s*Λ (linearTest g u)+Λ (linearTest (offset s g) u) := by
  have he := (binarySide h).cost_join u one_pos
  have hv : Λ 1 = 0 := by simp [Λ]
  simp only [one_mul,hv,zero_add,expect,Fintype.sum_bool,binary_ratio,
    Bool.false_eq_true,↓reduceIte] at he
  rw [← he]
  have hp := h.hs
  simp only [binarySide,twoWay,Bool.false_eq_true,↓reduceIte,sub_self,mul_zero,add_zero,
    mul_one]
  field_simp

end ReplicaMetric
end Visibility
