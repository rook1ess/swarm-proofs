module
public import Visibility.FullWitness

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Visibility.Star Astra.Binary Grow SBM
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n m k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}

omit [DecidableEq L] [NeZero n] in
theorem receive_mono (t : ℝ) {F G : Eval (Labels (n+1) L)} (h : F ≤ G)
    (Q : FiniteLaw (Labels n L)) : W.receive M t F Q ≤ W.receive M t G Q :=
  expect_mono _ fun _ => expect_mono _ fun _ => h _

omit [DecidableEq L] [NeZero n] in
theorem receive_sub (t : ℝ) (F G : Eval (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    W.receive M t (fun P => F P-G P) Q = W.receive M t F Q - W.receive M t G Q := by
  simp only [receive,inspectTest,condition,expect_sub]

omit [DecidableEq L] [NeZero n] in
theorem receive_mul (t r : ℝ) (F : Eval (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    W.receive M t (fun P => r*F P) Q = r*W.receive M t F Q := by
  simp only [receive,inspectTest,condition,expect_mul_left]

omit [DecidableEq L] [NeZero n] in
theorem receive_jensen (t : ℝ) (F : Eval (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    W.receive M t F Q ^ 2 ≤ W.receive M t (fun P => F P ^ 2) Q :=
  (sq_expect_le_expect_sq _ _).trans (expect_mono _ fun _ => sq_expect_le_expect_sq _ _)

def avgShift (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :=
  (uniform (Fin n)).expect fun i => distance₁ (SBM.vertex i.succ P) (SBM.vertex i Q)

def displacement (t : ℝ) (Q : FiniteLaw (Labels n L)) :=
  W.receive M t (avgShift Q) Q

theorem avg_square (Q : FiniteLaw (Labels n L)) (P : FiniteLaw (Labels (n+1) L)) :
    avgShift Q P ^ 2 ≤ Fintype.card L * ∑ l, shiftCoord l Q P := by
  unfold shiftCoord
  rw [← expect_fintype_sum,← expect_mul_left]
  apply (sq_expect_le_expect_sq _ _).trans
  exact expect_mono _ fun i => abs_sum_bound (fun l => recoil Q (indic (labelsAt n i) l) P)

theorem displacement_sq (sm : Small (t/n) b) (ht : 0 ≤ t) (hb : 1 ≤ b)
    (hd : 0 < d) (hp : 0 < ρ) (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b)
    (hρ : ∀ a, ρ ≤ M.prior.weight a) (Q : FiniteLaw (Labels n L)) :
    W.displacement M t Q ^ 2 ≤
      ((Fintype.card L:ℝ)^2*coordScale t b d ρ) * postBudget M t b Q := by
  apply (W.receive_jensen M t (avgShift Q) Q).trans
  apply (W.receive_mono M t (avg_square Q) Q).trans
  have hs : W.receive M t (fun P => ∑ l, shiftCoord l Q P) Q =
      ∑ l, W.receive M t (shiftCoord l Q) Q := by
    simp only [receive,inspectTest,condition,expect_fintype_sum]
  rw [W.receive_mul,hs]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
    W.coord_bound M sm ht hb hd hp hw hρ Q l) (Nat.cast_nonneg _)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

end Side
end Visibility
