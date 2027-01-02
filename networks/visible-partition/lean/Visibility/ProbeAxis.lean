module
public import Visibility.MarkedWindow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L] (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (D : Dual L) {δ s : ℝ}

def nearOne (δ : ℝ) (g : L → ℝ) := ∀ a, |g a-1| ≤ δ

def replace (g : L → ℝ) (S : Finset L) (a : L) := if a ∈ S then g a else 1

omit [Fintype L] in
theorem replace_next (g : L → ℝ) (S : Finset L) (j : L) (hj : j ∉ S) :
    along (replace g S) j (g j-1) 1 = replace g (insert j S) := by
  ext a
  by_cases ha : a=j
  · subst a;simp [along,replace,hj]
  simp [replace,along,ha]

omit [Fintype L] in
theorem replace_near (hδ : 0 ≤ δ) (hg : nearOne δ g) (S : Finset L) (j : L)
    (hj : j ∉ S) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    nearOne δ (along (replace g S) j (g j-1) s) := by
  intro a
  by_cases e : a=j
  · subst a
    simp only [along,replace,ite_eq_right hj,ite_true,add_sub_cancel_left,
      abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hg _)
  simp only [along,replace,ite_eq_right e,mul_zero,add_zero]
  split
  · exact hg a
  simp [hδ]

omit [DecidableEq L] [Fintype L] in
theorem near_box (hl : d ≤ 1-δ) (hu : 1+δ ≤ b) (hg : nearOne δ g) : Box d b g := by
  intro a
  constructor <;> linarith [(abs_le.mp (hg a)).1,(abs_le.mp (hg a)).2]

theorem traverse (hδ : 0 ≤ δ) (hg : nearOne δ g) {C : ℝ}
    (F : (L → ℝ) → ℝ) (G : (L → ℝ) → L → ℝ)
    (der : ∀ w j c u, nearOne δ (along w j c u) →
      HasDerivAt (fun z => F (along w j c z)) (c*G (along w j c u) j) u)
    (bd : ∀ w, nearOne δ w → ∀ j, |G w j| ≤ C) :
    |F g - F (fun _ => 1)| ≤ (Fintype.card L:ℝ)*(δ*C) := by
  have he (S : Finset L) :
      |F (replace g S)-F (fun _ => 1)| ≤ (S.card:ℝ)*(δ*C) := by
    induction S using Finset.induction_on with
    | empty => simp [show replace g ∅ = fun _ => 1 by ext;simp [replace]]
    | @insert j S hj ih =>
      let w := replace g S
      let c := g j-1
      let f := fun u => F (along w j c u)
      let f' := fun u => c*G (along w j c u) j
      have hr' (u) (hu : u ∈ Set.Icc (0:ℝ) 1) := replace_near hδ hg S j hj hu
      have hh (u) (hu : u ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (f' u) u :=
        der w j c u (hr' u hu)
      obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
        (fun u h => (hh _ h).continuousAt.continuousWithinAt)
        (fun u h => hh _ (Set.Ioo_subset_Icc_self h))
      simp only [f,f',w,c,along_zero,replace_next _ _ _ hj,sub_zero,div_one] at eq
      apply (abs_sub_le _ (F (replace g S)) _).trans
      rw [← eq,abs_mul,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        add_comm ((S.card:ℝ)*_)]
      have hh' := bd _ (hr' u (Set.Ioo_subset_Icc_self hu)) j
      exact add_le_add (mul_le_mul (hg j) hh' (abs_nonneg _) hδ) ih
  simpa only [show replace g Finset.univ = g by ext;simp [replace],Finset.card_univ] using he Finset.univ

end ReplicaMetric
end Visibility
