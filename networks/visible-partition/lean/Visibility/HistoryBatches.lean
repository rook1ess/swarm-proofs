module
public import Visibility.MarkControl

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

variable {A : Type*} [Fintype A] {J : Eval X}

omit [Fintype X] in
theorem var_iso {R : Side X A} (h : W.Iso R) (x : X) (f : Y → ℝ) (g : A → ℝ)
    (he : ∀ y, f y = g (h.e y)) : var (W.kernel x) f = var (R.kernel x) g := by
  have hh : (W.kernel x).expect f = (R.kernel x).expect g :=
    Fintype.sum_equiv h.e _ _ fun y => by simp only [he,h.channel]
  rw [var,var,covariance,covariance,hh]
  exact congrArg (fun c => c - (R.kernel x).expect g * (R.kernel x).expect g)
    (Fintype.sum_equiv h.e _ _ fun y => by simp only [he,h.channel])

theorem Controls.iso {R : Side X A} (h : W.Iso R) (g : Controls W V J) : Controls R V J := by
  intro Q
  rw [drift,← h.condition_eq]
  apply le_trans _ (g Q)
  apply le_of_eq
  apply expect_congr
  intro x
  apply expect_congr
  intro z
  exact (var_iso W h x _ _ (fun y => by simp only [response,h.post])).symm

theorem empty_control :
    Controls (copies W 0) V (fun _ => 0) := by
  intro Q
  have hz (x : X) (f : (Fin 0 → Y) → ℝ) : var ((copies W 0).kernel x) f = 0 := by
    let y : Fin 0 → Y := Fin.elim0
    have he : f = fun _ => f y := funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [he];simp [var,covariance]
  simp only [historyVariance,hz,drift,condition,excess,expect_const,sub_self,le_refl]

theorem Controls.batch (h : Controls W V J) (k : ℕ) :
    Controls (copies W k) V (fun Q => k*J Q) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,zero_mul] using empty_control W V
  | succ k ih =>
    have hh := Controls.iso (W.append (copies W k)) V (split_copies W k)
      (Controls.append W V (copies W k) h ih)
    simpa only [Nat.cast_succ,add_mul,one_mul,add_comm (J _)] using hh

omit [Fintype L] in
theorem band_site {a b : ℝ} {H : Side L Y} (h : Band H a b) (n : ℕ) [NeZero n] :
    Band (site H n) a b := by
  intro y x
  have he : intensity (site H n) y x = intensity H y.2 (x y.1) :=
    mul_div_mul_left _ _ (uniform_full y.1).ne'
  rw [he]
  exact h _ _

theorem retains_site {H : Side L Y} (n : ℕ) [NeZero n]
    (hh : ∀ i : Fin n, Retains (along H (SBM.labelsAt n i)) C) :
    Retains (site H n) C := by
  intro Q F hF
  rw [site,randomMark,mixture_condition]
  exact ((uniform (Fin n)).expect_const _).symm.le.trans
    (expect_mono _ fun i => hh i Q F hF)

end MarkFlow
end Visibility
