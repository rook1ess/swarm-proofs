module
public import Visibility.FiniteDecision

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Menu
open Pin Real MeasureTheory
variable {L A : Type*} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (D : Menu L A) {B : ℝ} {n : ℕ} [NeZero n]

omit [Nonempty A] [Fintype A] in
theorem fluctuation (hB : 0 ≤ B) (h : ∀ a i, |D.reward a i| ≤ B)
    (P : FiniteLaw (Labels n L)) (a : Fin n → A) :
    |P.expect (D.gain a) - D.utility (P.expect (D.avg a))| ≤
      B * √(defect (uniform (Fin n)) (SBM.labelsAt n) P) := by
  let p := uniform (Fin n)
  let v := SBM.labelsAt (L := L) n
  let g := fun x => D.avg a x - P.expect (D.avg a)
  have hv : P.expect (fun x => |g x|^2) ≤ B^2 * defect p v P := by
    have he : P.covariance (D.avg a) (D.avg a) ≤ B^2 * defect p v P :=
      variance_table p v P (fun i => D.reward (a i)) (fun i j => h _ _)
    rw [covariance_centered] at he
    simp only [sq_abs]
    simp only [sq] at he ⊢
    exact he
  have hh := (sq_expect_le_expect_sq P (fun x => |g x|)).trans hv
  have ha : P.expect (fun x => |g x|) ≤ B*√(defect p v P) := by
    apply (le_abs_self _).trans
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_sqrt (defect_pos _ _ _)]
    exact hh
  have he := abs_expect_sum P (fun x => D.gain a x - D.utility (P.expect (D.avg a)))
  rw [expect_sub,expect_const] at he
  exact he.trans ((expect_mono P (fun _ => D.lip _ _)).trans ha)

omit [Nonempty A] [Fintype A] in
theorem mean_score (P : FiniteLaw (Labels n L)) (a : Fin n → A) :
    P.expect (D.avg a) = (uniform (Fin n)).expect fun i =>
      linearTest (D.reward (a i)) (SBM.vertex i P) := by
  unfold avg
  rw [swap_expect]
  exact expect_congr _ fun i => (msg_sum _ _ _).symm

theorem value_error (hB : 0 ≤ B) (h : ∀ a i, |D.reward a i| ≤ B)
    (P : FiniteLaw (Labels n L)) :
    |D.value P - D.test (SBM.emp P)| ≤ B * √(defect (uniform (Fin n)) (SBM.labelsAt n) P) := by
  rw [test,SBM.emp,empirical_eval _ _ _ D.best_cont]
  let e := (uniform (Fin n)).expect fun i => D.best (SBM.vertex i P)
  apply abs_sub_le_iff.mpr
  constructor
  · obtain ⟨a,ha⟩ := D.optimal P
    have hm : P.expect (D.avg a) ≤ e := by
      rw [D.mean_score]
      exact expect_mono _ fun i => D.best_le _ _
    rw [ha]
    exact (sub_le_sub_left (D.mono hm) _).trans (abs_sub_le_iff.mp
      (D.fluctuation hB h P a)).1
  · choose a ha using fun i => D.best_eq (SBM.vertex i P)
    have hm : e = P.expect (D.avg a) := by
      rw [D.mean_score];exact expect_congr _ ha
    apply (sub_le_sub_left (D.payoff_le P a) _).trans
    change D.utility e - _ ≤ _
    rw [hm]
    exact (abs_sub_le_iff.mp (D.fluctuation hB h P a)).2

theorem sampled_error (hB : 0 ≤ B) (h : ∀ a i, |D.reward a i| ≤ B)
    (M : SBM L) (t : ℝ) (m : ℕ) :
    |M.graphEval (n := n) t m D.value - M.sampleEval t m n D.test| ≤
      B * √((Fintype.card L:ℝ)/√m) := by
  rw [M.sample_eval,SBM.graphEval,← Pin.sample_sub]
  apply (sample_abs _ _ _ _ _).trans
  apply (sample_mono (uniform (Fin n)) (SBM.labelsAt n) (M.iid n) (M.channel t) m
    (G := fun Q => B * √(defect (uniform (Fin n)) (SBM.labelsAt n) Q)) (D.value_error hB h)).trans
  rw [Pin.sample_mul]
  apply mul_le_mul_of_nonneg_left _ hB
  apply le_trans _ ((M.law n t).expect_const _).le
  exact expect_mono _ fun _ => pinned_defect _ _ _ _

end Menu
end Visibility
