module
public import Visibility.SampleSquare

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

theorem reveal_eval {X : Type*} [Fintype X] [DecidableEq X] (x : X) (f : X → ℝ) :
    (reveal id x).expect f = f x := by simp [Pin.reveal,expect]

def bareWeight (t : ℝ) (a : L) (x : Labels n L) (z : Fin k → Fin n) :=
  M.prior.weight a * exp (-t*(M.degree a-1)) * ∏ j, M.kernel a (x (z j))

theorem point_square (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (a : L) (k : ℕ) (x : Labels n L) :
    (positions n k).expect (fun z => (M.listWeight t a x z - M.bareWeight t a x z)^2) ≤
    4*(M.prior.weight a*exp t)^2*(4*b^2)^k*(listScale t b/n+t^2*M.labelErr a x ^ 2) := by
  let Q := reveal id x
  have hi (z : Fin k → Fin n) (j) : M.field a (kids Q z j) = M.kernel a (x (z j)) :=
    (msg_sum Q (labelsAt n (z j)) (M.kernel a)).trans (reveal_eval _ _)
  have hd : dependence (uniform (Fin n)) (labelsAt n) Q = 0 := by
    simp [dependence,Q,covariance,reveal_eval]
  have hl (z : Fin k → Fin n) : M.listed t a Q z = M.listWeight t a x z := reveal_eval _ _
  have hs (z : Fin k → Fin n) : M.star t a (kids Q z) = M.bareWeight t a x z := by
    simp only [star,bareWeight,hi]
  have he := M.joint_square sm hu a k Q
  simp only [squareGap,hl,hs,quadraticCost,hd,mul_zero,add_zero] at he
  simpa only [Q,reveal_eval] using he

def score (l : L) (_ : Fin n) (c : L) : ℝ := if c = l then 1 else 0

def tagDelta (Q : FiniteLaw (Labels n L)) (l : L) :=
  centered (labelsAt n) Q (score l)

omit [NeZero n] in
theorem tagDelta_le (Q : FiniteLaw (Labels n L)) (l : L) (i : Fin n) (x : Labels n L) :
    |tagDelta Q l i x| ≤ 1 := by
  have h (y : Labels n L) : score l i (labelsAt n i y) ∈ Set.Icc (0:ℝ) 1 := by
    unfold score; split <;> simp
  have h₁ := expect_nonneg Q fun y => (h y).1
  have h₂ := (expect_mono Q fun y => (h y).2).trans_eq (Q.expect_const 1)
  unfold tagDelta centered
  apply abs_le.mpr
  constructor <;> linarith [(h x).1,(h x).2]

end SBM
end Visibility
