module
public import Visibility.FiniteIncrement

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

def ScoreRisk (B : ℝ) := ∀ Q : FiniteLaw X, ∀ x, var (W.kernel x) (W.score Q) ≤ B

theorem variance_offset (c : ℝ) (f : X → ℝ) :
    var P (fun x => c + f x) = var P f := by
  rw [variance_square,variance_square,expect_add,expect_const]
  simp only [add_sub_add_left_eq_sub]

theorem reversed_score (y : Y) (z : Z) :
    (W.append V).score P (y,z) = V.score P z + W.score (P.posterior V.kernel z) y := by
  rw [← V.score_append W P z y,Side.score,Side.score,(Side.Iso.comm W V).output,
    (Side.Iso.comm W V).base];rfl

theorem ScoreRisk.append {U : Side X Y} {T : Side X Z}
    (h : ScoreRisk U C) (g : ScoreRisk T D) : ScoreRisk (U.append T) (D+C) := by
  intro Q x
  apply (product_bound (U.kernel x) (T.kernel x) ((U.append T).score Q)).trans
  apply add_le_add
  · apply le_trans _ ((U.kernel x).expect_const _).le
    apply expect_mono
    intro y
    simp only [Side.score_append,variance_offset]
    exact g _ _
  · apply le_trans _ ((T.kernel x).expect_const _).le
    apply expect_mono
    intro z
    simp only [reversed_score,variance_offset]
    exact h _ _

theorem ScoreRisk.iso {U : Side X Y} {T : Side X Z}
    (e : U.Iso T) (h : ScoreRisk U C) : ScoreRisk T C := by
  intro Q x
  apply le_trans _ (h Q x)
  exact (var_iso U e x _ _ (fun y => by rw [Side.score,Side.score,e.output,e.base])).symm.le

theorem ScoreRisk.batch {U : Side X Y} (h : ScoreRisk U C) (k : ℕ) :
    ScoreRisk (copies U k) (k*C) := by
  induction k with
  | zero =>
    intro Q x
    rw [funext (empty_score Q U),var]
    simp [covariance]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ScoreRisk.iso (split_copies U k) (h.append ih)

theorem fresh_risk (h : ScoreRisk V B) (k : ℕ) :
    freshVariance P W (copies V k) ≤ k*B := by
  apply le_trans _ (P.expect_const _).le
  apply expect_mono
  intro x
  exact (expect_mono (W.kernel x) fun y =>
    h.batch k (P.posterior W.kernel y) x).trans_eq ((W.kernel x).expect_const _)

theorem step_risk (h : ScoreRisk W B) (x : X) :
    (W.kernel x).expect (fun y => fluctuation P W x y ^ 2) ≤ B := by
  have he := h P x
  rw [variance_square] at he
  exact he

end MarkFlow
end Visibility
