module
public import Visibility.ProbeCover

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

namespace Covered
variable {hd : 0 < d}

theorem zero (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) :
    Covered hd b r (fun _ : Dual L => 0) := by
  intro ε hε
  refine ⟨∅,0,by simp,le_rfl,?_⟩
  intro D
  rw [zero_mul,add_zero,abs_zero]
  exact mul_nonneg hε.le (radius_nonneg D hd hb hr)

theorem sum {I : Type*} (hb : d ≤ b) (hr : 1 ≤ r) (s : Finset I)
    (F : I → Dual L → ℝ) (hf : ∀ i ∈ s, Covered hd b r (F i)) :
    Covered hd b r (fun D => ∑ i ∈ s, F i D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (L := L) hd hb hr)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem base (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (a : L) :
    Covered hd b r (fun D => D (position a)) := by
  intro ε hε
  refine ⟨∅,1,by simp,zero_le_one,?_⟩
  intro D
  rw [one_mul,signal,Finset.sum_empty,add_zero]
  exact (Finset.single_le_sum (f := fun i => |D (position i)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)).trans
    (le_add_of_nonneg_left (mul_nonneg hε.le (radius_nonneg D hd hb hr)))

theorem entropy (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g) :
    Covered hd b r (fun D => D (entropyTest hd g)) := by
  classical
  intro ε hε
  refine ⟨{g},1,by simpa using hg,zero_le_one,?_⟩
  intro D
  rw [one_mul,signal,Finset.sum_singleton]
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
    (le_add_of_nonneg_left (mul_nonneg hε.le (radius_nonneg D hd hb hr)))

theorem quotient_error {a u B : ℝ} (hu : 0 < u) (ha : u ≤ a) (hB : 0 ≤ B)
    {F G H : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) a, HasDerivAt F (G s) s)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) a, HasDerivAt G (H s) s)
    (hh : ∀ s ∈ Set.Icc (0:ℝ) a, |H s| ≤ B) :
    |G 0-u⁻¹*(F u-F 0)| ≤ B*u := by
  have he (s) (hs : s ∈ Set.Icc (0:ℝ) u) : s ∈ Set.Icc (0:ℝ) a := ⟨hs.1,hs.2.trans ha⟩
  have hv (s) (hs : s ∈ Set.Icc (0:ℝ) u) : ‖G s-G 0‖ ≤ B*u := by
    have hi := (convex_Icc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hg z (he z hz)).hasDerivWithinAt) (fun z hz => hh z (he z hz))
      (show (0:ℝ) ∈ Set.Icc 0 u from ⟨le_rfl,hu.le⟩) hs
    rw [sub_zero,Real.norm_eq_abs s,abs_of_nonneg hs.1] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hs.2 hB)
  have hw (s) (hs : s ∈ Set.Icc (0:ℝ) u) :
      HasDerivWithinAt (fun z => F z-z*G 0) (G s-G 0) (Set.Icc 0 u) s := by
    have h' : HasDerivAt (fun z => z*G 0) (G 0) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (G 0)
    exact ((hf s (he s hs)).fun_sub h').hasDerivWithinAt
  have hi := (convex_Icc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    hw hv (show (0:ℝ) ∈ Set.Icc 0 u from ⟨le_rfl,hu.le⟩) ⟨hu.le,le_rfl⟩
  simp only [zero_mul,sub_zero,Real.norm_eq_abs,abs_of_pos hu] at hi
  rw [show G 0-u⁻¹*(F u-F 0) = -(F u-u*G 0-F 0)/u by field_simp;ring,
    abs_div,abs_neg,abs_of_pos hu,div_le_iff₀ hu]
  exact hi

end Covered
end ReplicaMetric
end Visibility
