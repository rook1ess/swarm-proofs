module
public import Visibility.ReceiveMotion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

def mismatch (t : ℝ) (f : C(Msg L,ℝ)) (Q : FiniteLaw (Labels n L)) :=
  M.rootTest t (W.kernelTest f) Q-W.prediction M t f (emp Q)

omit [NeZero n] in
theorem marked_value (P : FiniteLaw (Labels (n+1) L)) (f : C(Msg L,ℝ)) :
    condition (W.atLabel 0).kernel (fun R => f (SBM.vertex 0 R)) P =
      W.kernelTest f (SBM.vertex 0 P) := by
  simp only [condition,W.vertex_update,W.vertex_output]
  rfl

theorem receive_challenge (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) (Q : FiniteLaw (Labels n L)) :
    W.receive M t (fun P => W.challenge M t f (SBM.vertex 0 P) (emp Q)) Q =
      W.mismatch M t f Q * W.discrepancy M t f (emp Q) := by
  have h (y : Obs (Fin n)) :
      condition (W.atLabel 0).kernel (fun P => f (SBM.vertex 0 P)) (M.after t Q y) =
      W.kernelTest f (M.newRoot t Q y) := by
    rw [W.marked_value,SBM.vertex,M.after_root sm hu]
  unfold receive inspectTest challenge
  simp only [condition,expect_mul_right,expect_sub,expect_const]
  unfold condition at h
  simp only [h]
  rfl

theorem receive_distance (t : ℝ) (Q : FiniteLaw (Labels n L)) :
    W.receive M t (fun P => siteDist P Q) Q = 2/((n:ℝ)+1)+W.displacement M t Q := by
  simp only [siteDist,moveDist,displacement,avgShift,receive,inspectTest,
    condition,expect_add,expect_const]

theorem challenge_bound (sm : Small (t/n) b) (ht : 0 ≤ t) (hu : ∀ a i, M.kernel a i ≤ b)
    (f : C(Msg L,ℝ)) {C : ℝ} (hc : 0 ≤ C) (hl : ∀ u v, |f u-f v| ≤ C*distance₁ u v)
    (Q : FiniteLaw (Labels n L)) :
    W.receive M t (fun P => W.challenge M t f (SBM.vertex 0 P) (emp P)) Q ≤
      W.changeFactor t b f C * (2/((n:ℝ)+1)+W.displacement M t Q) +
      W.valueSize t b f * |W.mismatch M t f Q| := by
  have h (P : FiniteLaw (Labels (n+1) L)) :
      W.challenge M t f (SBM.vertex 0 P) (emp P)-W.challenge M t f (SBM.vertex 0 P) (emp Q) ≤
      W.changeFactor t b f C*siteDist P Q :=
    (le_abs_self _).trans (W.challenge_motion M ht sm.hpos hu f hc hl _ _ _)
  have he := W.receive_mono M t h Q
  rw [receive_sub,W.receive_challenge M sm hu,receive_mul,W.receive_distance] at he
  apply (sub_le_iff_le_add.mp he).trans
  apply add_le_add le_rfl
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (W.discrepancy_bound M ht hu f Q) (abs_nonneg _)

end Side
end Visibility
