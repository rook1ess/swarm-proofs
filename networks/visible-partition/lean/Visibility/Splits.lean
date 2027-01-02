module
public import Visibility.Coarsest

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

variable {L : Type*} [Fintype L]

def count (r : Setoid L) := Nat.card (Quotient r)

theorem count_pos [Nonempty L] (r : Setoid L) : 0 < count r := by
  have : Nonempty (Quotient r) := Nonempty.map (Quotient.mk r) inferInstance
  exact Nat.card_pos

theorem count_le (r : Setoid L) : count r ≤ Fintype.card L := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := r))

/-- A strict refinement of a finite partition strictly increases its size. -/
theorem count_strict {r s : Setoid L} (h : ∀ a b, s.r a b → r.r a b)
    (hne : r ≠ s) : count r < count s := by
  let _ := Fintype.ofFinite (Quotient r)
  let _ := Fintype.ofFinite (Quotient s)
  let f : Quotient s → Quotient r := Quotient.map id (fun a b => h a b)
  have hf : Function.Surjective f := Quotient.map_surjective _ Function.surjective_id
  have hi : ¬ Function.Injective f := by
    intro hi
    apply hne
    exact Setoid.ext fun a b => ⟨fun hr => Quotient.eq.mp
      (hi (a₁ := Quotient.mk s a) (a₂ := Quotient.mk s b) (Quotient.eq.mpr hr)),h a b⟩
  simpa only [count,Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective f hf hi

/-- Splits are detected on the two open sides. This includes a transition
whose new information occurs only at strictly larger densities. -/
def Splits (R : ℝ → Setoid L) :=
  {t : ℝ | 0 < t ∧ ∀ s u, 0 < s → s < t → t < u → R s ≠ R u}

def Increasing (R : ℝ → Setoid L) :=
  ∀ s u, 0 < s → s < u → ∀ a b, (R u).r a b → (R s).r a b

def below (R : ℝ → Setoid L) (t : ℝ) := sSup (count ∘ R '' Set.Ioo 0 t)

theorem below_attained {t : ℝ} (ht : 0 < t) (R : ℝ → Setoid L) :
    ∃ s : ℝ, 0 < s ∧ s < t ∧ count (R s) = below R t := by
  have hh : BddAbove (count ∘ R '' Set.Ioo 0 t) := by
    refine ⟨Fintype.card L,?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact count_le _
  obtain ⟨s,hs,he⟩ := Nat.sSup_mem ((Set.nonempty_Ioo.mpr ht).image (count ∘ R)) hh
  exact ⟨s,hs.1,hs.2,he⟩

theorem split_bound [Nonempty L] {R : ℝ → Setoid L} (h : Increasing R) :
    (Splits R).Finite ∧ (Splits R).ncard ≤ Fintype.card L - 1 := by
  let J := Finset.Ico 1 (Fintype.card L)
  have hp {t : ℝ} (ht : t ∈ Splits R) {u : ℝ} (hu : t < u) : below R t < count (R u) := by
    obtain ⟨s,hs,hst,he⟩ := below_attained ht.1 R
    rw [← he]
    exact count_strict (h s u hs (hst.trans hu)) (ht.2 s u hs hst hu)
  have hm : Set.MapsTo (below R) (Splits R) (J : Set ℕ) := by
    intro t ht
    have hu := hp ht (lt_add_one t)
    obtain ⟨s,_,_,he⟩ := below_attained ht.1 R
    exact Finset.mem_Ico.mpr ⟨he ▸ count_pos _,hu.trans_le (count_le _)⟩
  have hg {t u : ℝ} (ht : t ∈ Splits R) (hu : t < u) : below R t < below R u := by
    obtain ⟨s,h1,h2⟩ := exists_between hu
    apply (hp ht h1).trans_le
    unfold below
    apply le_csSup _ (show count (R s) ∈ count ∘ R '' Set.Ioo 0 u from ⟨s,⟨ht.1.trans h1,h2⟩,rfl⟩)
    refine ⟨Fintype.card L,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact count_le _
  have hi : Set.InjOn (below R) (Splits R) := by
    intro t ht u hu he
    exact le_antisymm (le_of_not_gt fun h' => (hg hu h').ne he.symm)
      (le_of_not_gt fun h' => (hg ht h').ne he)
  exact ⟨Set.Finite.of_injOn hm hi J.finite_toSet,
    (Set.ncard_le_ncard_of_injOn _ hm hi J.finite_toSet).trans_eq
      ((Set.ncard_coe_finset J).trans (Nat.card_Ico _ _))⟩

theorem SBM.split_bound_of_order (M : SBM L) (ξ : ℝ → Law L)
    (h : ∀ s u, 0 < s → s < u → Astra.Refines (ξ s) (ξ u)) :
    Increasing (fun t => M.relation (ξ t)) ∧
      (Splits (fun t => M.relation (ξ t))).Finite ∧
      (Splits (fun t => M.relation (ξ t))).ncard ≤ Fintype.card L - 1 := by
  have : Nonempty L := M.inhabited
  have hi : Increasing (fun t => M.relation (ξ t)) :=
    fun s u hs hsu _ _ => M.same_mono (h s u hs hsu)
  exact ⟨hi,split_bound hi⟩

end Visibility
