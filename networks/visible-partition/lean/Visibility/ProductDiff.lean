module
public import Visibility.CycleLaw

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
variable {I X : Type*} [Fintype X] {s : Finset I}

theorem bounded_prod {f : I → ℝ} (hf : ∀ i ∈ s, f i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i ∈ s, f i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i hi => (hf i hi).1),
    (Finset.prod_le_prod₀ (fun i hi => (hf i hi).1)
      (fun i hi => (hf i hi).2)).trans_eq Finset.prod_const_one⟩

theorem bounded_mean (P : FiniteLaw X) {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    P.expect f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨P.expect_nonneg fun x => (hf x).1,
    (P.expect_mono fun x => (hf x).2).trans_eq (P.expect_const _)⟩

theorem scalar_diff {a b c d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hd.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd.2)
    (mul_le_of_le_one_left (abs_nonneg _) ha.2)

theorem product_diff {f g : I → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) (s : Finset I) :
    |(∏ i ∈ s, f i)-(∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i-g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    exact (scalar_diff (hf i) (bounded_prod (fun j _ => hg j))).trans (add_le_add le_rfl ih)

variable {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq X]

theorem factor (p : X → FiniteLaw Y) (sets : I → Finset X)
    (f : I → (X → Y) → ℝ) (s : Finset I)
    (hf : ∀ i, OnCoords (f i) (sets i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (sets i) (sets j)) :
    (FiniteLaw.pi p).expect (fun z => ∏ i ∈ s, f i z) =
      ∏ i ∈ s, (FiniteLaw.pi p).expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [← ih (fun a ha b hb => hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))]
    apply Cycles.independent_functions _ (sets i) (s.biUnion sets) _ (hf i)
    · intro x y he
      exact Finset.prod_congr rfl fun j hj => hf j x y fun k hk =>
        he k (Finset.mem_biUnion.mpr ⟨j,hj,hk⟩)
    apply Finset.disjoint_left.mpr
    intro e he h
    obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hd i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
      (by rintro rfl; contradiction)) he hj'

end Weighted
end Visibility
