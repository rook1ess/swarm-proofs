module
public import Visibility.HoldoutMoments

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

open ScoreTest Astra.Binary

namespace Holdout
variable {C L : Type*} [Fintype C] {k m : ℕ} [NeZero m]

abbrev HeldScore (k m : ℕ) := Graph k → Fans k m → Fin m → Set.Icc (-1:ℝ) 1

def leaves (v : Batch L k m) : Fans k m := fun i => (v i).2

def testCorr (f : L → ℝ) (X : HeldScore k m) (z : Sample k L × Batch L k m) :=
  |(uniform (Fin m)).expect fun i => (X z.1.2 (leaves z.2) i).val * f (z.2 i).1|

def full (X : HeldScore k m) : Score (k+m) := fun g =>
  Fin.append (fun _ => ⟨0,by simp⟩) (X (views k m g).1 (views k m g).2.1)

def observeSample (z : Sample (k+m) L) : Sample k L × Batch L k m :=
  (((rows k m L z.1).1,(views k m z.2).1),fun i => ((rows k m L z.1).2 i,(views k m z.2).2.1 i))

theorem full_corr (f : L → ℝ) (X : HeldScore k m) (z : Sample (k+m) L) :
    correlation f (full X) z = (m:ℝ)/(↑(k+m:ℕ):ℝ) * testCorr f X (observeSample z) := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  simp only [correlation,signedSum,full,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    zero_mul,Finset.sum_const_zero,zero_add,testCorr,expect_uniform,Fintype.card_fin,observeSample,
    rows_right,abs_div,Nat.abs_cast]
  unfold leaves
  field_simp

def weighted (h : Mark (Fin k)) (c : Coeff C) (y : Obs (Fin k)) : Set.Icc (-1:ℝ) 1 :=
  ⟨(∑ i, pgf h (level i) y * c.val i) / scale C,by
    have hm (i) : pgf h (level i) y * c.val i ∈ Set.Icc (0:ℝ) 1 := by
      have hu := pgf_interval h (level_interval i) y
      exact ⟨mul_nonneg hu.1 (c.property i).1,
        (mul_le_of_le_one_right hu.1 (c.property i).2).trans hu.2⟩
    refine ⟨(by norm_num : (-1:ℝ) ≤ 0).trans
      (div_nonneg (Finset.sum_nonneg fun i _ => (hm i).1) (scale_pos C).le),?_⟩
    rw [div_le_one (scale_pos C)]
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hm i).2)).trans_eq
    simp [Orders,scale]⟩

theorem weighted_mean (f : L → ℝ) (v : Batch L k m) (h : Mark (Fin k)) (c : Coeff C) :
    (uniform (Fin m)).expect (fun j => (weighted h c (v j).2).val * f (v j).1) =
      combine (signed h f v) c.val / scale C := by
  simp only [weighted,div_mul_eq_mul_div,expect_div,Finset.sum_mul,expect_sum,combine,signed,
    ← expect_mul_right]
  apply congrArg (· / scale C)
  apply Finset.sum_congr rfl
  intro i _
  apply expect_congr
  intro j
  ring

variable {I : Type*}
abbrev Reader (C : Type*) [Fintype C] (I : Type*) :=
  (I → Orders C → ℝ) → I × Coeff C

def chooseScore (D : Reader C I) (H : Graph k → I → Mark (Fin k)) : HeldScore k m :=
  fun g v j =>
    let a := D (fun i => observed (H g i) v)
    weighted (H g a.1) a.2 (v j)

theorem chosen_corr (D : Reader C I) (H : Graph k → I → Mark (Fin k)) (f : L → ℝ)
    (z : Sample k L × Batch L k m) :
    let a := D (fun i => observed (H z.1.2 i) (leaves z.2))
    testCorr f (chooseScore D H) z =
      |combine (signed (H z.1.2 a.1) f z.2) a.2.val| / scale C := by
  intro a
  unfold testCorr
  change |(uniform (Fin m)).expect (fun j =>
    (weighted (H z.1.2 a.1) a.2 (z.2 j).2).val * f (z.2 j).1)| = _
  rw [weighted_mean,abs_div,abs_of_pos (scale_pos C)]

end Holdout
end Visibility
