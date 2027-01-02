module
public import Visibility.SmoothProbe

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Astra.Binary
variable {L : Type*} [Fintype L] [DecidableEq L] {Y Z : Type} [Fintype Y] [Fintype Z]
  (W : Side L Y) (U : Side L Z) (M : SBM L)
  {t b d δ : ℝ} {n : ℕ} [NeZero n] (m r : ℕ) [NeZero m] [NeZero r]

theorem observe_sum {I : Type*} (S : Finset I) (F : I → Eval (Labels n L)) :
    W.observe M t m (fun Q => ∑ i ∈ S, F i Q) = ∑ i ∈ S, W.observe M t m (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [observe_const]
  | @insert a S ha ih => simp only [Finset.sum_insert ha,observe_add,ih]

theorem grid_derivative (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) {S : Finset (Msg L)} (hS : M.Grid S δ) :
    M.H (W.meanLaw M t m n) ≤ W.derivative M t m n +
      SBM.slopeCost (L := L) d b t m n + (∑ v ∈ S, W.fluctuation M t m n v) + 2*δ := by
  let μ := W.meanLaw M t m n
  let G := fun v (Q : FiniteLaw (Labels n L)) => |M.probe (SBM.emp Q) v - M.probe μ v|
  have h (Q : FiniteLaw (Labels n L)) : M.H μ ≤
      M.H (SBM.emp Q) + ((∑ v ∈ S, G v Q)+2*δ) := by
    apply (M.grid_variation hS μ (SBM.emp Q)).trans_eq
    unfold G
    simp only [abs_sub_comm (M.probe μ _)]
  have he := W.observe_mono M t m n (F := fun _ => M.H μ)
    (G := fun Q => M.H (SBM.emp Q) + ((∑ v ∈ S, G v Q)+2*δ)) h
  rw [observe_const,observe_add,observe_add,observe_const,observe_sum] at he
  have hh := (abs_sub_le_iff.mp (W.derivative_error M hd sm hw
    (Nat.pos_of_ne_zero (NeZero.ne m)))).2
  apply he.trans
  rw [← add_assoc]
  exact add_le_add (add_le_add (sub_le_iff_le_add'.mp hh) le_rfl) le_rfl

theorem smooth_derivative (hd : 0 < d) (sm : Small (t/n) b)
    (hw : ∀ a i, M.kernel a i ∈ Set.Icc d b) {S : Finset (Msg L)} (hS : M.Grid S δ)
    {E : ℝ} (he : ∀ v ∈ S, W.avgFluct U M t m n r v ≤ E) :
    M.H (W.smoothedLaw U M t m n r) ≤ W.rate U M t m n r +
      SBM.slopeCost (L := L) d b t m n + S.card * E + 2*δ := by
  apply (W.smooth_H U M m n r t).trans
  apply (expect_mono _ (fun k : Fin r =>
    (W.rounds U k.val).grid_derivative M m hd sm hw hS)).trans
  rw [expect_add,expect_add,expect_add,expect_const,expect_const,expect_sum]
  have hh := Finset.sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul] at hh
  exact add_le_add (add_le_add le_rfl hh) le_rfl

end Side
end Visibility
