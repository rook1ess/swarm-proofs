module
public import Visibility.FreshScores

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
variable {n k : ℕ} {L : Type*}

def fillScore (h : k ≤ n) (X : Score k) : Score n := fun g i =>
  if hi : i.val < k then X (prefixGraph h g) ⟨i.val,hi⟩ else ⟨0,by simp⟩

theorem fill_sum (h : k ≤ n) (X : Score k) (f : L → ℝ) (z : Sample n L) :
    signedSum f (fillScore h X) z = signedSum f X (prefixSample h z) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have hl (i : Fin k) : fillScore h X z.2 (Fin.castAdd r i) = X (prefixGraph h z.2) i := by
    simp [fillScore,i.isLt]
  have hr (i : Fin r) : (fillScore h X z.2 (Fin.natAdd k i)).val = 0 := by
    simp [fillScore]
  rw [signedSum,Fin.sum_univ_add]
  simp only [hl,hr,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem fill_corr (h : k ≤ n) (hk : 0 < k) (X : Score k) (f : L → ℝ) (z : Sample n L) :
    correlation f (fillScore h X) z = (k:ℝ)/n * correlation f X (prefixSample h z) := by
  rw [correlation,correlation,fill_sum,abs_div,abs_div,Nat.abs_cast,Nat.abs_cast]
  field_simp

namespace Experiment
variable (E : Experiment)

def score : Algorithm := fun n =>
  if h : 0 < E.batch n then
    have : NeZero (E.batch n) := ⟨h.ne'⟩
    fillScore (E.fits n) (E.blockSoft (E.batch n))
  else fun _ _ => ⟨0,by simp⟩

theorem score_corr (hn : 0 < E.batch n) [NeZero (E.batch n)] (f : L → ℝ)
    (z : Sample n L) (δ : ℝ) (hδ : 0 < δ)
    (h : δ < correlation f (E.blockSoft (E.batch n)) (prefixSample (E.fits n) z)) :
    δ/2 < correlation f (E.score n) z := by
  have hk := E.size_pos (E.batch n)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le (E.fits n))
  have hw : E.w+2 ≤ E.size (E.batch n) := by
    rw [E.size_eq]
    exact Nat.le_mul_of_pos_right _ hn
  have hr : (1:ℝ)/2 ≤ (E.size (E.batch n):ℝ)/n := by
    rw [div_le_div_iff₀ (by norm_num) hp,one_mul,mul_comm]
    have := E.slack n
    exact_mod_cast (by omega : n ≤ 2*E.size (E.batch n))
  have he : E.score n = fillScore (E.fits n) (E.blockSoft (E.batch n)) := by
    rw [score,dite_eq_left hn]
  rw [he]
  apply lt_of_lt_of_eq _ (fill_corr (E.fits n) hk (E.blockSoft (E.batch n)) f z).symm
  rw [div_eq_mul_one_div,mul_comm δ]
  exact (mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 1/2)).trans_le
    (mul_le_mul_of_nonneg_right hr (hδ.trans h).le)

end Experiment

def softLabels : Algorithm := fun n g => (decode (pick g)).score n g

end Net
end Visibility
