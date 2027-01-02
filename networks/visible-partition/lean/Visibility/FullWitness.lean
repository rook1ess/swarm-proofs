module
public import Visibility.FullExchange
public import Visibility.PointBirth

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def prediction (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) :=
  M.bpValue t μ (W.kernelTest f)

def discrepancy (t : ℝ) (f : C(Msg L,ℝ)) (μ : Law L) :=
  Visibility.Star.eval f μ - W.prediction M t f μ

def challenge (t : ℝ) (f : C(Msg L,ℝ)) (u : Msg L) (μ : Law L) :=
  (f u-W.prediction M t f μ) * W.discrepancy M t f μ

theorem full_witness (t s : ℝ) (f : C(Msg L,ℝ)) (i : Fin n) :
    W.fullEval M t (fun P => W.challenge M s f (SBM.vertex i P) (emp P)) =
    W.fullEval M (n := n) t (fun P => W.discrepancy M s f (emp P) ^ 2) := by
  apply (W.full_mean M t (W.challenge M s f) i).trans
  have he (P : FiniteLaw (Labels n L)) :
      (uniform (Fin n)).expect (fun j => W.challenge M s f (SBM.vertex j P) (emp P)) =
      W.discrepancy M s f (emp P) ^ 2 := by
    have hp : (uniform (Fin n)).expect (fun j => f (SBM.vertex j P)) =
        Visibility.Star.eval f (emp P) :=
      (pool_eval f (fun j => SBM.vertex j P)).symm
    unfold challenge
    rw [expect_mul_right,expect_sub,expect_const,hp,sq]
    rfl
  rw [funext he]

def valueSize (t b : ℝ) (f : C(Msg L,ℝ)) :=
  ‖f‖ + exp (t*b)*‖W.kernelTest f‖

def testFactor (t b : ℝ) (f : C(Msg L,ℝ)) (C : ℝ) :=
  testMove t b ‖W.kernelTest f‖ (‖f‖+2*C)

def changeFactor (t b : ℝ) (f : C(Msg L,ℝ)) (C : ℝ) :=
  W.valueSize t b f * (C+2*W.testFactor t b f C)

omit [DecidableEq L] in
theorem value_pos (t b : ℝ) (f : C(Msg L,ℝ)) : 0 ≤ W.valueSize t b f := by
  unfold valueSize;positivity

omit [DecidableEq L] in
theorem change_pos (t b : ℝ) (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) :
    0 ≤ W.changeFactor t b f C := by
  unfold changeFactor testFactor testMove valueSize;positivity

theorem discrepancy_bound (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) (Q : FiniteLaw (Labels n L)) :
    |W.discrepancy M t f (emp Q)| ≤ W.valueSize t b f := by
  apply (abs_sub _ _).trans
  apply add_le_add _ (M.bpSize ht hu _ _)
  rw [emp_as_pool,Visibility.Star.pool_eval]
  exact abs_expect_le _ fun _ => f.norm_coe_le_norm _

theorem challenge_motion (ht : 0 ≤ t) (hb : 0 < b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (u : Msg L) (P : FiniteLaw (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    |W.challenge M t f u (emp P)-W.challenge M t f u (emp Q)| ≤
    W.changeFactor t b f C * siteDist P Q := by
  let A := fun μ => f u-W.prediction M t f μ
  let D := W.discrepancy M t f
  let B := W.testFactor t b f C
  have h : |W.prediction M t f (emp P)-W.prediction M t f (emp Q)| ≤ B*siteDist P Q := by
    unfold B testFactor testMove
    rw [mul_assoc]
    exact M.bpMove ht hb hu (W.kernelTest f) (by positivity) (W.test_lip f hc hl) P Q
  have h₁ : |A (emp P)| ≤ W.valueSize t b f :=
    (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (M.bpSize ht hu _ _))
  have h₂ : |A (emp P)-A (emp Q)| ≤ B*siteDist P Q := by
    unfold A;rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact h
  have h₃ : |D (emp P)-D (emp Q)| ≤ (C+B)*siteDist P Q := by
    unfold D discrepancy
    rw [sub_sub_sub_comm,add_mul]
    apply (abs_sub _ _).trans
    apply add_le_add _ h
    rw [emp_as_pool,emp_as_pool,Visibility.Star.pool_eval,Visibility.Star.pool_eval]
    exact coupling_one _ _ hc hl
  change |A (emp P)*D (emp P)-A (emp Q)*D (emp Q)| ≤ _
  rw [show A (emp P)*D (emp P)-A (emp Q)*D (emp Q) =
    A (emp P)*(D (emp P)-D (emp Q)) + (A (emp P)-A (emp Q))*D (emp Q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul h₁ h₃ (abs_nonneg _) (W.value_pos _ _ _))
    (mul_le_mul h₂ (W.discrepancy_bound M ht hu f Q)
      (abs_nonneg _) ((abs_nonneg _).trans h₂))).trans_eq ?_
  unfold changeFactor B;ring

end Side
end Visibility
