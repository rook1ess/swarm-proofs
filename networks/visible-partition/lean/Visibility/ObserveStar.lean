module
public import Visibility.CavityStep

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open Pin Grow Astra.Binary

theorem obs_eval {X Y : Type*} [Fintype X] [Fintype Y] (p : FiniteLaw X)
    (K : X → FiniteLaw Y) (y : Y) (f : X → ℝ) :
    (p.output K).weight y * (p.posterior K y).expect f =
      p.expect (fun x => (K x).weight y * f x) := by
  simp only [expect,Finset.mul_sum,← mul_assoc,bayes]

namespace SBM
variable {L : Type*} [Fintype L] {n : ℕ} (M : SBM L) {t b : ℝ}

def inspect (t : ℝ) (x : Labels (n+1) L) :=
  M.fan t (x 0) (fun i : Fin n => x i.succ)

def updateOld (t : ℝ) (x : Labels n L) :=
  M.prior.output fun a => M.fan t a x

def after (t : ℝ) (P : FiniteLaw (Labels n L)) (y : Obs (Fin n)) :=
  (M.extend P).posterior (M.inspect t) y

theorem inspect_cons (t : ℝ) (a : L) (x : Labels n L) :
    M.inspect t (Grow.cons a x) = M.fan t a x := by
  simp [inspect,cons_zero,cons_succ]

theorem inspect_output (t : ℝ) (P : FiniteLaw (Labels n L)) :
    (M.extend P).output (M.inspect t) = M.birth t P := by
  apply weights_ext
  intro y
  change (M.extend P).expect (fun x => (M.inspect t x).weight y) = _
  rw [M.extend_eval]
  simp only [inspect_cons]
  rfl

theorem update_output (t : ℝ) (P : FiniteLaw (Labels n L)) :
    P.output (M.updateOld t) = M.birth t P := by
  apply weights_ext
  intro y
  exact swap_expect P M.prior fun x a => (M.fan t a x).weight y

variable (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
include sm hu
variable [DecidableEq L]

theorem after_root (P : FiniteLaw (Labels n L)) (y : Obs (Fin n)) :
    message (M.after t P y) (labelsAt (n+1) 0) = M.newRoot t P y := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ (M.birth_pos sm hu P y).ne'
  change (M.birth t P).weight y *
    (Pin.marginal (M.after t P y) (labelsAt (n+1) 0)).weight a =
    (M.birth t P).weight y * (M.prior.posterior (M.fanGiven t P) y).weight a
  rw [Pin.weight,← M.inspect_output,after,obs_eval,M.inspect_output,M.extend_eval]
  have he (c) : P.expect (fun x => (M.inspect t (Grow.cons c x)).weight y *
      indic (labelsAt (n+1) 0) a (Grow.cons c x)) =
      (M.fanGiven t P c).weight y * (if c = a then 1 else 0) := by
    simp only [inspect_cons,indic,labelsAt,cons_zero]
    change P.expect (fun x => (M.fan t c x).weight y * (if c = a then 1 else 0)) = _
    exact P.expect_mul_right _ _
  simp only [he,birth,bayes]
  simp [expect]

theorem after_old (P : FiniteLaw (Labels n L)) (y : Obs (Fin n)) (i : Fin n) :
    message (M.after t P y) (labelsAt (n+1) i.succ) =
      message (P.posterior (M.updateOld t) y) (labelsAt n i) := by
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ (M.birth_pos sm hu P y).ne'
  change (M.birth t P).weight y *
    (Pin.marginal (M.after t P y) (labelsAt (n+1) i.succ)).weight a =
    (M.birth t P).weight y *
    (Pin.marginal (P.posterior (M.updateOld t) y) (labelsAt n i)).weight a
  rw [Pin.weight,Pin.weight,← M.inspect_output,after,obs_eval,M.inspect_output,
    ← M.update_output,obs_eval,M.extend_eval,swap_expect]
  apply expect_congr
  intro x
  simp only [indic,labelsAt,inspect_cons,cons_succ,expect_mul_right]
  rfl

end SBM
end Visibility
