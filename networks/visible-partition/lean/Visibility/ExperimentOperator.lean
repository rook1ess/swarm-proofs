module
public import Visibility.PacketLimits
public import Mathlib.Analysis.Normed.Algebra.Exponential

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

/-- The discrete topology here allows arbitrary bounded posterior tests. -/
structure Point (X : Type*) [Fintype X] where
  law : FiniteLaw X

instance : TopologicalSpace (Point X) := ⊥
instance : DiscreteTopology (Point X) := ⟨rfl⟩

abbrev Test (X : Type*) [Fintype X] := Point X →ᵇ ℝ
abbrev Operator (X : Type*) [Fintype X] := Test X →L[ℝ] Test X

def unpack (f : Test X) : Eval X := fun Q => f ⟨Q⟩

theorem norm_bound (f : Test X) (Q : FiniteLaw X) : |unpack f Q| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs];exact f.norm_coe_le_norm _

theorem package {F : Eval X} (h : Limited F) : ∃ f : Test X, unpack f = F := by
  obtain ⟨B,_,hB⟩ := h
  exact ⟨ofNormedAddCommGroup (fun q : Point X => F q.law)
    continuous_of_discreteTopology B (fun q => by rw [Real.norm_eq_abs];exact hB _),rfl⟩

def transportTest : Test X →ₗ[ℝ] Test X where
  toFun f := ofNormedAddCommGroup
    (fun q : Point X => condition W.kernel (unpack f) q.law)
    continuous_of_discreteTopology ‖f‖ (fun q => by
      rw [Real.norm_eq_abs];exact abs_expect_le _ fun _ => norm_bound f _)
  map_add' f g := by
    ext q
    change (q.law.output W.kernel).expect
      (fun y => unpack f (q.law.posterior W.kernel y)+unpack g (q.law.posterior W.kernel y)) = _
    rw [expect_add];rfl
  map_smul' a f := by
    ext q
    change (q.law.output W.kernel).expect
      (fun y => a*unpack f (q.law.posterior W.kernel y)) = _
    rw [expect_mul_left];rfl

def act : Operator X := (transportTest W).mkContinuous 1 (by
  intro f
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro q
  rw [Real.norm_eq_abs]
  exact abs_expect_le _ fun _ => norm_bound f _)

theorem act_eval (f : Test X) : unpack (act W f) P = condition W.kernel (unpack f) P := rfl

theorem act_commute : Commute (act W) (act V) := by
  apply ContinuousLinearMap.ext
  intro f
  ext q
  exact condition_comm q.law W.kernel V.kernel (unpack f)

theorem act_append : act (W.append V) = act W * act V := by
  apply ContinuousLinearMap.ext
  intro f
  ext q
  exact W.append_condition V q.law (unpack f)

theorem act_power (k : ℕ) : act (copies W k) = act W ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply ContinuousLinearMap.ext
    intro f
    ext q
    exact empty_column q.law (unpack f) _
  | succ k ih =>
    rw [pow_succ',← ih,← act_append]
    apply ContinuousLinearMap.ext
    intro f
    ext q
    exact (split_copies W k).condition_eq q.law (unpack f) |>.symm

end MarkFlow
end Visibility
