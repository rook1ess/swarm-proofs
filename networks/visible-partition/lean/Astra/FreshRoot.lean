module

public import Astra.HiddenMove

@[expose] public section
noncomputable section
namespace Astra
open Function FiniteLaw Signal Binary

variable {L Y : Type} [Fintype L] [Nonempty L] [Fintype Y] {n : ℕ}
  (i : Fin n) (p : FiniteLaw (Labels n L))

def FreeAt := ∀ f : Labels n L → ℝ,
    p.expect f = p.expect (fun x => (uniform L).expect (fun a => f (update x i a)))

def refresh (Q : L → Labels n L → FiniteLaw Y) (x : Labels n L) :=
  (uniform L).output fun b => Q (x i) (update x i b)

theorem FreeAt.view (h : FreeAt i p) (Q : L → Labels n L → FiniteLaw Y) :
    RootView i p (refresh i Q) Q := by
  intro y f
  rw [h (fun x => (refresh i Q x).weight y*f x),swap_expect p (uniform L)]
  apply (uniform L).expect_congr
  intro a
  conv_rhs => rw [h]
  apply p.expect_congr
  intro x
  simp only [refresh,output,update_self,update_idem,expect_mul_right]

namespace Sym
variable [Nontrivial L] [DecidableEq L] [NeZero n]
    (S : Sym L) {t : ℝ} (s : Small (t/n) S.upper) (H : L → FiniteLaw Y)

def branches (t : ℝ) (a : L) (x : Labels n L) :=
  (H a).bind fun _ => trial (S.starWeights a x) (t/n)
def starProxy (t : ℝ) (a : L) := (H a).bind fun _ => trial (S.starMeans p a) (t/n)
def freshStar (t : ℝ) := refresh i (S.branches (n := n) H t)

def starDeviation (t : ℝ) :=
  Real.sqrt (momentCost (S.maxCoef t) S.upper*(Direction.noisy S n).corr p)

include s in
theorem branches_move (a : L) :
    p.after (S.branches H t a) (sitesGap p) ≤ S.starDeviation p t / S.r := by
  have he : S.branches (n := n) H t a =
      tagged (H a) (fun _ => (S.childRead s p a).send) := by
    unfold childRead; rw [relative_send]; rfl
  rw [he,tagged_after,expect_const]
  exact S.move_star p s a

include s in
theorem branches_close (a : L) :
    variation (rootObs p (S.branches H t) a) (S.starProxy p H t a) ≤ S.starDeviation p t := by
  let R := S.childRead s p a
  have he : rootObs p (S.branches H t) a = (H a).bind (fun _ => p.output R.send) := by
    unfold R childRead; rw [relative_send]
    apply ext_weight
    exact fun y => p.expect_mul_left _ _
  rw [he,starProxy,variation_bind]
  exact (R.variation_chi p).trans (Real.sqrt_le_sqrt
    ((le_add_of_nonneg_right ((Direction.noisy S n).displacement_nonneg R p)).trans
      (S.child_moment s p a)))

include s in
theorem fresh_move (h : FreeAt i p) :
    p.after (S.freshStar i H t) (sitesGap p) ≤ 2/n+S.starDeviation p t/S.r := by
  apply ((FreeAt.view i p h (S.branches H t)).movement_all S).trans
  exact add_le_add le_rfl (((uniform L).expect_mono (S.branches_move p s H)).trans_eq
    (expect_const _ _))

include s in
theorem fresh_pay (h : FreeAt i p) {k : ℕ} {f : Msg L → ℝ} (hf : SampleTest k f) :
    |p.after (S.freshStar i H t) (fun r => f (siteBelief r i)) -
      (uniform L).readPay (S.starProxy p H t) f| ≤ 3*((k:ℝ)+1)*S.starDeviation p t := by
  rw [freshStar,(FreeAt.view i p h (S.branches H t)).root_pay]
  apply (read_lip hf _ _ _).trans
  exact mul_le_mul_of_nonneg_left (((uniform L).expect_mono (S.branches_close p s H)).trans_eq
    (expect_const _ _)) (by positivity)

end Sym
end Astra
