module
public import Visibility.MarkPrediction
public import Visibility.SampleSplit

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM.Marker
open Pin
variable {L C : Type*} [Fintype L] [DecidableEq L] {M : SBM L} {π : Grouping L C}
    {n m : ℕ} [NeZero n] {t b : ℝ} (D : Marker M π t)

def propose (Q : FiniteLaw (Labels n L)) := toMark (D.choose (emp Q)) Q

theorem proposal (hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) :
    D.gap/2 * (1 - success (M.Separated π (D.gap/2)) D.propose Q) ≤
      D.loss (emp Q) + 2 * Fintype.card L * b *
      Real.sqrt (defect (uniform (Fin n)) (labelsAt n) Q) := by
  classical
  let c := D.choose (emp Q)
  let E := fun a x => |M.intensity (D.propose Q) x a - M.response c.val (emp Q) a|
  let g := M.Separated π (D.gap/2) (D.propose Q)
  have hv (x) : D.gap/2 * hit (fun x => ¬ g x) x ≤ D.loss (emp Q) + 2 * ∑ a, E a x := by
    have hp (a) : 0 ≤ E a x := abs_nonneg _
    have hsum (a) : E a x ≤ ∑ i, E i x :=
      Finset.single_le_sum (f := fun i => E i x) (fun _ _ => hp _) (Finset.mem_univ a)
    by_cases h : g x
    · simp only [hit,not_true_eq_false,h,ite_false,mul_zero]
      exact add_nonneg (D.nonneg _) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun a _ => hp a))
    · have he : hit (fun x => ¬ g x) x = 1 := by simp [hit,h]
      rw [he,mul_one]
      unfold g Separated at h
      push Not at h
      obtain ⟨p,hh,hl⟩ := h
      have hu₁ := abs_le.mp (hsum p.1)
      have hu₂ := abs_le.mp (hsum p.2)
      have hu₃ := abs_lt.mp hl
      have hw := D.bound (emp Q) p hh
      unfold c at hu₁ hu₂
      rcases le_total 0 (M.response (D.choose (emp Q)).val (emp Q) p.1 -
          M.response (D.choose (emp Q)).val (emp Q) p.2) with hw'|hw'
      · rw [abs_of_nonneg hw'] at hw
        linarith
      · rw [abs_of_nonpos hw'] at hw
        linarith
  have hh := Q.expect_mono hv
  rw [expect_mul_left,expect_add,expect_const,expect_mul_left,expect_sum] at hh
  unfold Pin.success
  rw [← prob_compl]
  apply hh.trans
  have hl : ∑ a, Q.expect (E a) ≤
      Fintype.card L * (b * Real.sqrt (defect (uniform (Fin n)) (labelsAt n) Q)) := by
    simpa only [Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (Finset.univ : Finset L) (fun a => Q.expect (E a)) _
        (fun a _ => intensity_deviation hb hu c Q a))
  linarith

theorem lists (hb : 0 ≤ b) (hu : ∀ a i, M.kernel a i ≤ b) (hm : 0 < m) (s : ℝ) :
    ∃ U : Graph n → (Fin m → L) → Mark (Fin n),
      D.gap/2 * (1 - prob (M.joint n s) (fun z =>
        covered (M.Separated π (D.gap/2)) (U z.2) z.1)) ≤
      M.sampleEval s m n D.loss + 2 * Fintype.card L * b *
        Real.sqrt ((Fintype.card L:ℝ)/Real.sqrt m) := by
  have : Nonempty L := M.inhabited
  let p := uniform (Fin n)
  let V := labelsAt (L := L) n
  let G := M.Separated π (D.gap/2) (n := n)
  let A := success G D.propose
  let K := 2 * (Fintype.card L:ℝ) * b
  choose U hU using fun g : Graph n => random_list p V (M.post s g) G D.propose hm
  refine ⟨U,?_⟩
  have hp : sample p V (M.iid n) (M.channel s) m A ≤
      prob (M.joint n s) (fun z => covered G (U z.2) z.1) := by
    apply ((M.law n s).expect_mono hU).trans_eq
    rw [prob,Model.joint,expect_bind]
    exact disintegrate (M.iid n) (M.channel s) (fun x g => hit (covered G (U g)) x)
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) (half_pos D.pos).le).trans
  have he := sample_mono p V (M.iid n) (M.channel s) m
    (F := fun Q => D.gap/2 * (1-A Q))
    (G := fun Q => D.loss (emp Q) + K * Real.sqrt (defect p V Q)) (D.proposal hb hu)
  rw [sample_mul,Pin.sample_sub,Pin.sample_const _ _ _ _ hm,sample_add,sample_mul] at he
  apply he.trans
  rw [M.sample_eval]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
  apply le_trans _ ((M.law n s).expect_const _).le
  exact expect_mono _ fun _ => pinned_defect _ _ _ _

end SBM.Marker
end Visibility
