module
public import Visibility.ReceiveChallenge

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

omit [DecidableEq L] [NeZero n] in
theorem full_mono (t : ℝ) {F G : Eval (Labels n L)} (h : F ≤ G) :
    W.fullEval M t F ≤ W.fullEval M t G :=
  expect_mono _ fun _ => expect_mono _ fun _ => h _

omit [DecidableEq L] [NeZero n] in
theorem full_sqrt (t : ℝ) {F : Eval (Labels n L)} {B : ℝ}
    (h : W.fullEval M t (fun P => F P ^ 2) ≤ B) :
    W.fullEval M t (fun P => |F P|) ≤ √B := by
  let r := W.fullEval M t (fun P => |F P|)
  have hr : r^2 ≤ B := by
    apply le_trans _ h
    unfold r fullEval condition
    apply (sq_expect_le_expect_sq _ _).trans
    apply expect_mono
    intro y
    apply (sq_expect_le_expect_sq _ _).trans
    simp only [sq_abs,le_refl]
  exact (le_abs_self r).trans ((Real.sqrt_sq_eq_abs r).symm.le.trans (Real.sqrt_le_sqrt hr))

omit [DecidableEq L] [NeZero n] in
theorem full_add (t : ℝ) (F G : Eval (Labels n L)) :
    W.fullEval M t (fun P => F P+G P) = W.fullEval M t F + W.fullEval M t G := by
  simp only [fullEval,condition,expect_add]

omit [DecidableEq L] [NeZero n] in
theorem full_mul (t r : ℝ) (F : Eval (Labels n L)) :
    W.fullEval M t (fun P => r*F P) = r*W.fullEval M t F := by
  simp only [fullEval,condition,expect_mul_left]

omit [DecidableEq L] [NeZero n] in
theorem full_const (t r : ℝ) : W.fullEval M (n := n) t (fun _ => r) = r := by
  simp only [fullEval,condition,expect_const]

def rootCharge (t b : ℝ) (f : C(Msg L,ℝ)) (C : ℝ) :=
  testCharge t b (‖f‖+2*C) (W.kernelTest f)

theorem full_birth (ht : 0 < t) (sm : Small (oldDensity n t/n) b)
    (hd : 0 < d) (hp : 0 < ρ) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v) :
    let s := oldDensity n t
    W.fullEval M (n := n) s (fun Q => W.mismatch M s f Q ^ 2) ≤
    W.rootCharge s b f C * cavityCap M s b ρ n (W.meanDependence M t (n+1)) := by
  intro s
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  apply (W.full_mono M s (point_birth M sm hs.le (fun a i => (hw a i).2) (W.kernelTest f)
    (by positivity : 0 ≤ ‖f‖+2*C) (W.test_lip f hc hl))).trans
  rw [full_mul]
  exact mul_le_mul_of_nonneg_left (W.full_post_budget M ht sm hd hp hw hρ)
    (by unfold testCharge; positivity)

theorem full_displacement (ht : 0 < t) (sm : Small (oldDensity n t/n) b) (hb : 1 ≤ b)
    (hd : 0 < d) (hp : 0 < ρ) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) :
    let s := oldDensity n t
    W.fullEval M (n := n) s (fun Q => W.displacement M s Q ^ 2) ≤
    ((Fintype.card L:ℝ)^2*coordScale s b d ρ) *
      cavityCap M s b ρ n (W.meanDependence M t (n+1)) := by
  intro s
  have hs := old_pos ht (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  apply (W.full_mono M s (W.displacement_sq M sm hs.le hb hd hp hw hρ)).trans
  rw [full_mul]
  exact mul_le_mul_of_nonneg_left (W.full_post_budget M ht sm hd hp hw hρ)
    (by unfold coordScale; positivity)

end Side
end Visibility
