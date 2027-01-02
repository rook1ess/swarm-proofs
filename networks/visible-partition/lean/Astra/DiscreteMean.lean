module

public import Astra.Dominance
public import Astra.UpperContact

@[expose] public section
noncomputable section
namespace Astra
open FiniteLaw

def meanSeq (m : ℕ) [NeZero m] (f : ℕ → ℝ) (j : ℕ) :=
  (uniform (Fin m)).expect fun i => f (j+i.val)

def BoundedSteps (u : ℕ → ℝ) (b : ℝ) :=
  Steps u (fun j => u (j+1)-u j) ∧ ∀ j, u (j+1)-u j ∈ Set.Icc 0 b

def diffSeq (u : ℕ → ℝ) (j : ℕ) := u (j+1)-u j

variable {m n : ℕ} [NeZero m] [NeZero n] {b : ℝ} {u : ℕ → ℝ}

theorem meanSeq_range (m : ℕ) [NeZero m] (f : ℕ → ℝ) (j : ℕ) :
    meanSeq m f j = (∑ i ∈ Finset.range m, f (j+i))/m := by
  rw [meanSeq,expect_uniform,Fintype.card_fin,Finset.sum_range (f := fun i => f (j+i))]

theorem meanSeq_shift (j : ℕ) (h : ∀ i, u i ∈ Set.Icc 0 b) :
    meanSeq m (fun i => u (i+1)) j - meanSeq m u j ≤ b/m := by
  rw [meanSeq_range,meanSeq_range,← sub_div,← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh := Signal.sum_increments h j 1 m
  simpa using hh

theorem meanSeq_step (u : ℕ → ℝ) (j : ℕ) :
    diffSeq (meanSeq m u) j = meanSeq m (diffSeq u) j := by
  simp only [diffSeq,meanSeq,expect_sub,show ∀ i : Fin m, j+1+i.val = j+i.val+1 by
    intro i; omega]

theorem BoundedSteps.mono (h : BoundedSteps u b) : Monotone u :=
  monotone_nat_of_le_succ fun j => sub_nonneg.mp (h.2 j).1

theorem BoundedSteps.smooth (h : BoundedSteps u b) : BoundedSteps (meanSeq m u) b := by
  constructor
  · refine ⟨?_,fun _ => rfl⟩
    change Monotone (diffSeq (meanSeq m u))
    intro i j hij
    rw [meanSeq_step,meanSeq_step]
    exact expect_mono _ fun k => h.1.1 (Nat.add_le_add_right hij k.val)
  · intro j
    change diffSeq (meanSeq m u) j ∈ Set.Icc 0 b
    rw [meanSeq_step]
    exact expect_interval _ fun _ => h.2 _

theorem BoundedSteps.mean_lip (h : BoundedSteps u b) (j k : ℕ) :
    diffSeq (meanSeq m u) (j+k) - diffSeq (meanSeq m u) j ≤ k*(b/m) := by
  rw [meanSeq_step,meanSeq_step,meanSeq_range,meanSeq_range,← sub_div,← mul_div_assoc,
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he := Signal.sum_increments (a := diffSeq u) h.2 j k m
  simpa only [show ∀ i : ℕ, j+k+i = j+i+k by intro i; omega] using he

theorem BoundedSteps.smooth_gap (h : BoundedSteps u b) (j : ℕ) :
    meanSeq m u j - u j ∈ Set.Icc 0 (m*b) := by
  rw [meanSeq,← (uniform (Fin m)).expect_const (u j),← expect_sub]
  apply expect_interval
  intro i
  have he := (h.1.sandwich j i.val).2
  exact ⟨sub_nonneg.mpr (h.mono (Nat.le_add_right _ _)),
    he.trans (mul_le_mul (by exact_mod_cast i.isLt.le) (h.2 _).2
      (h.2 _).1 (Nat.cast_nonneg _))⟩

end Astra
