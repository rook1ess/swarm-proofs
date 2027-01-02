module
public import Visibility.CompactChoices

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ScoreTest
variable {C : Type*} [Fintype C] {p w : C → ℝ}

abbrev Coeff (C : Type*) [Fintype C] :=
  {c : Orders C → ℝ // ∀ i, c i ∈ Set.Icc (0:ℝ) 1}

def discrepancy (x y : Orders C → ℝ) := ∑ i, |x i - y i|

theorem discrepancy_pos (x y : Orders C → ℝ) : 0 ≤ discrepancy x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem discrepancy_bound (x y : Orders C → ℝ) (i : Orders C) : |x i-y i| ≤ discrepancy x y :=
  Finset.single_le_sum (f := fun j => |x j-y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem discrepancy_triangle (x y z : Orders C → ℝ) :
    discrepancy x z ≤ discrepancy x y + discrepancy z y := by
  rw [discrepancy,discrepancy,discrepancy,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (abs_sub_le _ _ _).trans_eq (congrArg (_ + ·) (abs_sub_comm _ _))

theorem combine_le (c : Coeff C) (x y : Orders C → ℝ) :
    |combine x c.val - combine y c.val| ≤ discrepancy x y := by
  rw [combine,combine,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul,abs_mul,abs_of_nonneg (c.property i).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (c.property i).2

def cube (C : Type*) := Set.Icc (fun _ : C => (0:ℝ)) (fun _ => 1)

theorem profile_margin (hp : ∀ a, 0 < p a) (hw : ∃ a, w a ≠ 0)
    {K : Set (C → ℝ)} (hk : IsCompact K) (hi : ∀ x ∈ K, Function.Injective x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ F : Finset (Coeff C), ∀ x ∈ K, ∃ c ∈ F,
      ∀ y ∈ cube C, δ ≤ discrepancy (profile p x) (profile p y) + |combine (profile w y) c.val| := by
  let g := fun x (c : Coeff C) y =>
    discrepancy (profile p x) (profile p y) + |combine (profile w y) c.val|
  apply compact_choices hk (show IsCompact (cube C) from isCompact_Icc) g
  · intro c
    unfold g discrepancy combine profile moment
    fun_prop
  · intro x hx
    obtain ⟨c,hc,he⟩ := common_score hp hw (hi x hx)
    refine ⟨⟨c,hc⟩,fun y _ => ?_⟩
    by_cases h : profile p x = profile p y
    · exact add_pos_of_nonneg_of_pos (discrepancy_pos _ _) (abs_pos.mpr (he y h))
    · have hd : 0 < discrepancy (profile p x) (profile p y) := by
        apply lt_of_le_of_ne (discrepancy_pos _ _)
        intro hz
        apply h
        funext i
        exact sub_eq_zero.mp (abs_nonpos_iff.mp ((discrepancy_bound _ _ i).trans_eq hz.symm))
      exact add_pos_of_pos_of_nonneg hd (abs_nonneg _)

end ScoreTest
end Visibility
