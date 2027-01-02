module
public import Visibility.GatedChannel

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

variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)

theorem gate_excess (F : Eval X) : excess (gate W hp) F P = p*excess W F P := by
  rw [excess,gate_condition,excess];ring

theorem gate_gain : gapInfo (gate W hp) P = p^2*gapInfo W P := by
  rw [gapInfo,gate_excess,funext (fun Q => gate_info Q W hp),excess_mul,sq,mul_assoc]
  rfl

theorem gate_retains (h : Retains W (1/2)) : Retains (gate W hp) (1/2) := by
  intro Q F hF
  rw [gate_condition]
  linarith only [mul_le_mul_of_nonneg_left (h Q F hF) hp.1.le,
    mul_nonneg (sub_nonneg.mpr hp.2.le) (hF Q)]

omit [Fintype X] in
theorem gate_band {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) (h : Band W a b) :
    Band (gate W hp) a b := by
  intro y x
  cases y with
  | inl u =>
    have he : intensity (gate W hp) (.inl u) x = intensity W u x :=
      mul_div_mul_left _ _ hp.1.ne'
    rw [he];exact h _ _
  | inr u =>
    have he : intensity (gate W hp) (.inr u) x = 1 := div_self (sub_pos.mpr hp.2).ne'
    rw [he];exact ⟨ha,hb⟩

omit [Fintype X] in
theorem gate_cross (x a b : X) : cross (gate W hp) x a b = p*cross W x a b+(1-p) := by
  have he (c : X) (y : Y) : shift (gate W hp) x c (.inl y) = shift W x c y :=
    mul_div_mul_left _ _ hp.1.ne'
  have hf (c : X) : shift (gate W hp) x c (.inr ()) = 1 := div_self (sub_pos.mpr hp.2).ne'
  rw [cross]
  change (gatedLaw hp (W.kernel x)).expect _ = _
  rw [gate_expect]
  simp only [he,hf,mul_one,cross]

omit [Fintype L] in
theorem gate_edits {A : Side (Labels n L) Y} (h : Edits A (1+C)) :
    Edits (gate A hp) (1+p*C) := by
  intro x a
  constructor
  · intro i
    rw [gate_cross];linarith only [mul_le_mul_of_nonneg_left ((h x a).1 i) hp.1.le]
  · intro i j he
    rw [gate_cross,(h x a).2 i j he];ring

omit [Fintype L] in
theorem gated_batch [NeZero n] (H : Side L Y) (h : MomentBound H C) (hc : 0 ≤ C)
    (hk : (k:ℝ)*p/n ≤ D) : Edits (copies (gate (site H n) hp) k) (exp (D*C)) := by
  apply ((gate_edits hp (site_edits H h)).copies k).weaken
  have hv := hp.1
  apply le_trans (b := exp (p*(C/n))^k)
  · exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (p*(C/n))]) _
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right hk hc)
  exact le_of_eq (by ring)

end MarkFlow
end Visibility
