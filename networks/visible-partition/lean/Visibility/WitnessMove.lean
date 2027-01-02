module
public import Visibility.TransportBP

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Pin Real Visibility.Star Astra.Binary
variable {L Y : Type*} [Fintype L] [DecidableEq L] [Fintype Y]
  {n m k : ℕ} [NeZero n] (M : SBM L) {t b : ℝ}

def resSize (t b r : ℝ) := r + exp (t*b)*r

def testMove (t b r C : ℝ) := exp (t*2*b)*(r+2*C)

def costMove (t b r C : ℝ) := resSize t b r * (C+2*testMove t b r C)

omit [DecidableEq L] in
theorem res_pos (t b : ℝ) (f : C(Msg L,ℝ)) : 0 ≤ resSize t b ‖f‖ := by
  unfold resSize; positivity

omit [DecidableEq L] in
theorem cost_pos (t b : ℝ) (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) :
    0 ≤ costMove t b ‖f‖ C := by
  unfold costMove testMove resSize; positivity

theorem emp_as_pool (Q : FiniteLaw (Labels n L)) : emp Q = Visibility.Star.pool (fun i => vertex i Q) := rfl

theorem res_size (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) (Q : FiniteLaw (Labels n L)) :
    |M.residual t f (emp Q)| ≤ resSize t b ‖f‖ := by
  apply (abs_sub _ _).trans
  apply add_le_add _ (M.bpSize ht hu _ f)
  rw [emp_as_pool,Visibility.Star.pool_eval]
  exact abs_expect_le _ fun i => f.norm_coe_le_norm _

theorem witness_size (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) (u : Msg L) (Q : FiniteLaw (Labels n L)) :
    |M.witnessTest ht f (u,emp Q)| ≤ (resSize t b ‖f‖)^2 := by
  rw [witnessTest,ContinuousMap.coe_mk,abs_mul,sq]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (M.bpSize ht hu _ f)))
    (M.res_size ht hu f Q) (abs_nonneg _) (res_pos _ _ _)

theorem res_move (ht : 0 ≤ t) (hb : 0 < b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (P : FiniteLaw (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    |M.residual t f (emp P) - M.residual t f (emp Q)| ≤
    (C+testMove t b ‖f‖ C)*siteDist P Q := by
  rw [residual,residual,sub_sub_sub_comm,add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [emp_as_pool,emp_as_pool,Visibility.Star.pool_eval,Visibility.Star.pool_eval]
    exact coupling_one _ _ hc hl
  · rw [testMove,mul_assoc]
    exact M.bpMove ht hb hu f hc hl P Q

theorem witness_move (ht : 0 ≤ t) (hb : 0 < b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (u : Msg L) (P : FiniteLaw (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    |M.witnessTest ht f (u,emp P) - M.witnessTest ht f (u,emp Q)| ≤
      costMove t b ‖f‖ C * siteDist P Q := by
  let A := fun μ => f u-M.bpValue t μ f
  let D := M.residual t f
  have h₁ : |A (emp P)| ≤ resSize t b ‖f‖ :=
    (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm _) (M.bpSize ht hu _ f))
  have h₂ : |A (emp P)-A (emp Q)| ≤ testMove t b ‖f‖ C*siteDist P Q := by
    unfold A testMove
    rw [sub_sub_sub_cancel_left,abs_sub_comm,mul_assoc]
    exact M.bpMove ht hb hu f hc hl P Q
  change |A (emp P)*D (emp P)-A (emp Q)*D (emp Q)| ≤ _
  rw [show A (emp P)*D (emp P)-A (emp Q)*D (emp Q) =
    A (emp P)*(D (emp P)-D (emp Q)) + (A (emp P)-A (emp Q))*D (emp Q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul h₁ (M.res_move ht hb hu f hc hl P Q)
    (abs_nonneg _) (res_pos _ _ _)) (mul_le_mul h₂ (M.res_size ht hu f Q)
    (abs_nonneg _) ((abs_nonneg _).trans h₂))).trans_eq ?_
  unfold costMove; ring

end SBM
end Visibility
