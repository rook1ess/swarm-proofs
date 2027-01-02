module

public import Astra.LocalEnergy

@[expose] public section
noncomputable section
namespace Astra.Chain
open Finset

def inside (I : Finset ℤ) (w : ℕ) (f : ℤ → ℤ → ℝ) (i : ℤ) :=
  avg w (fun j => if j ∈ I then f i j else 0) i

theorem cancel (I : Finset ℤ) (w : ℕ) {f : ℤ → ℤ → ℝ}
    (h : ∀ i j, f i j = -f j i) : ∑ i ∈ I, inside I w f i = 0 := by
  let g (i j : ℤ) := if j ∈ window w i then f i j else 0
  have hg (i j : ℤ) : g i j = -g j i := by
    unfold g
    simp only [window_symm w i j]; split
    · exact h i j
    · simp
  have he (i : ℤ) : inside I w f i = (∑ j ∈ I, g i j) / spanSize w := by
    unfold inside avg g
    rw [← sum_filter,← sum_filter]
    congr 2
    ext j
    simp only [mem_filter,and_comm]
  have hs : (∑ i ∈ I, ∑ j ∈ I, g i j) = -(∑ i ∈ I, ∑ j ∈ I, g i j) := by
    conv => lhs; rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => hg j i
  simp only [he,← sum_div,show (∑ i ∈ I, ∑ j ∈ I, g i j) = 0 by linarith,zero_div]

theorem exterior_le (I : Finset ℤ) (w : ℕ) (f : ℤ → ℤ → ℝ)
    (hf : ∀ i j, f i j = -f j i) (r : ℤ → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i)
    (h : ∀ i ∈ I, ∀ j ∈ window w i, j ∉ I → f i j ≤ r i) :
    ∑ i ∈ I, avg w (f i) i ≤ ∑ i ∈ I, r i := by
  calc
    _ ≤ ∑ i ∈ I, (inside I w f i + r i) := by
      apply sum_le_sum
      intro i hi
      rw [inside,← avg_const w i (r i),← avg_add]
      apply avg_mono
      intro j hj
      split
      · exact le_add_of_nonneg_right (hr i hi)
      · rw [zero_add]; exact h i hi j hj ‹_›
    _ = _ := by rw [sum_add_distrib,cancel _ _ hf,zero_add]

theorem step_sum (f : ℤ → ℝ) (a b : ℤ) (h : a ≤ b) :
    ∑ i ∈ Icc a b, (f (i-1) - f i) = f (a-1) - f b := by
  have he : ∑ i ∈ Icc a b, f (i-1) = ∑ i ∈ Icc (a-1) (b-1), f i := by
    refine sum_bij' (fun j _ => j-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_Icc]; intros; first | omega | trivial
  have hi : insert b (Icc (a-1) (b-1)) = insert (a-1) (Icc a b) := by
    ext j; simp only [mem_insert,mem_Icc]; omega
  have hh := congrArg (fun s : Finset ℤ => ∑ i ∈ s, f i) hi
  rw [sum_insert (by simp only [mem_Icc]; omega),sum_insert (by simp only [mem_Icc]; omega)] at hh
  rw [sum_sub_distrib,he]
  linarith

variable {L : Type*} [Fintype L] (S : Sym L) (w : ℕ) {x y : Profile L}

theorem flow_swap (x y : Profile L) (i j : ℤ) : flow S x y i j = -flow S x y j i := by
  simp [flow]

variable [DecidableEq L] [Nonempty L]

def full (L : Type*) [Fintype L] [DecidableEq L] [Nonempty L] : Balanced L :=
  ⟨reveal L,reveal_centered⟩

def height (x : Profile L) (i : ℤ) := cc S (x i) (full L)

theorem full_allowed {t : ℝ} (E : Engine S t) : Allowed S E (full L) :=
  refines_reveal (E.T (full L)).property

theorem height_bound (x : Profile L) (i : ℤ) :
    0 ≤ height S x i ∧ height S x i ≤ cc S (full L) (full L) :=
  ⟨S.coupling_nonneg _ _,cc_mono S (b := full L) (refines_reveal (x i).property) _⟩

theorem gap_bound (h : Le x y) (i j : ℤ) :
    0 ≤ gap S x y i j ∧ gap S x y i j ≤ height S y i - height S x i := by
  refine ⟨sub_nonneg.mpr (cc_mono S (h i) (x j)),?_⟩
  unfold gap height
  rw [cc_symm S (y i),cc_symm S (x i),cc_symm S (y i),cc_symm S (x i)]
  exact S.polarize (h i) (refines_reveal (x j).property)

theorem height_anti (h : Decr x) : Antitone (height S x) :=
  fun i j hij => cc_mono S (h i j hij) _

theorem height_mono (h : Le x y) (i : ℤ) : height S x i ≤ height S y i :=
  cc_mono S (h i) _

theorem flow_le (h : Le x y) (i j : ℤ) :
    flow S x y i j ≤ height S y j - height S x j :=
  (sub_le_self _ (gap_bound S h i j).1).trans (gap_bound S h j i).2

end Astra.Chain
