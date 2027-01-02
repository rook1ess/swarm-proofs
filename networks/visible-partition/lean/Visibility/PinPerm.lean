module
public import Visibility.IndexPerm

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Reindex
open Pin Equiv
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {e : Perm X} {p q : FiniteLaw X} {a : Perm Y} {K H : X → FiniteLaw Y}

def Aligned (e : Perm X) (p q : FiniteLaw X) := ∀ x, q.weight (e x) = p.weight x

theorem Aligned.eval (h : Aligned e p q) {f g : X → ℝ} (hf : ∀ x, g (e x) = f x) :
    q.expect g = p.expect f := by
  rw [expect,expect,← Equiv.sum_comp e (fun x => q.weight x * g x)]
  simp only [h _,hf]

theorem Aligned.output (h : Aligned e p q) (hk : ∀ x, Aligned a (K x) (H (e x))) :
    Aligned a (p.output K) (q.output H) :=
  fun y => h.eval (f := fun x => (K x).weight y) (g := fun x => (H x).weight (a y))
    (fun x => hk x y)

theorem Aligned.posterior (h : Aligned e p q) (hk : ∀ x, Aligned a (K x) (H (e x))) (y : Y) :
    Aligned e (p.posterior K y) (q.posterior H (a y)) := by
  intro x
  simp only [FiniteLaw.posterior,h.output hk _,h x,hk x y]

variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} (π : Perm (Fin n))
    {P Q : FiniteLaw (Labels n L)}

theorem pin_aligned (i : Fin n) (x : Labels n L) :
    Aligned (Equiv.refl L) (Pin.reveal (SBM.labelsAt n i) x)
      (Pin.reveal (SBM.labelsAt n (π i)) (labels L π x)) := by
  intro a
  simp [Pin.reveal,SBM.labelsAt,labels_apply]
  rfl

theorem msg_perm (h : Aligned (labels L π) P Q) (i : Fin n) :
    SBM.vertex (π i) Q = SBM.vertex i P :=
  Subtype.ext (funext (h.output (pin_aligned π i)))

variable [NeZero n]

theorem emp_perm (h : Aligned (labels L π) P Q) : SBM.emp Q = SBM.emp P := by
  apply Visibility.Star.ext_law
  intro f
  change Visibility.Star.eval f (Visibility.Star.pool (fun i => SBM.vertex i Q)) =
    Visibility.Star.eval f (Visibility.Star.pool (fun i => SBM.vertex i P))
  rw [Visibility.Star.pool_eval,Visibility.Star.pool_eval,← expect_comp π]
  simp only [msg_perm π h]

theorem steps_perm {F G : Eval (Labels n L)}
    (hf : ∀ P Q, Aligned (labels L π) P Q → G Q = F P)
    (k : ℕ) (h : Aligned (labels L π) P Q) :
    steps (uniform (Fin n)) (SBM.labelsAt n) k G Q =
      steps (uniform (Fin n)) (SBM.labelsAt n) k F P := by
  induction k generalizing P Q with
  | zero => exact hf _ _ h
  | succ k ih =>
    rw [Pin.succ,Pin.succ,Pin.next,Pin.next,← expect_comp π]
    apply expect_congr
    intro i
    apply (h.output (pin_aligned π i)).eval
    intro a
    exact ih (h.posterior (pin_aligned π i) a)

end Reindex
end Visibility
