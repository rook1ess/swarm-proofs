module
public import Visibility.ListLikelihood

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Star
open Function
open scoped Classical
variable {n k : ℕ}

def listings (k : ℕ) (s : Finset (Fin n)) :=
  Finset.univ.filter (fun z : Fin k → Fin n => Injective z ∧ occupied z = s)

theorem mem_listings (s : Finset (Fin n)) (z : Fin k → Fin n) :
    z ∈ listings k s ↔ Injective z ∧ occupied z = s := by simp [listings]

theorem listing_card (k : ℕ) (s : Finset (Fin n)) :
    (listings k s).card = if k = s.card then k.factorial else 0 := by
  split
  · rename_i hk
    subst k
    let toList := fun (e : Fin s.card ≃ s) (i : Fin s.card) => (e i).val
    have hc := Fintype.card_equiv ((Fintype.equivFinOfCardEq
      (show Fintype.card s = s.card by simp)).symm)
    rw [Fintype.card_fin] at hc
    rw [← hc,← Finset.card_univ]
    symm
    refine Finset.card_bij (fun e _ => toList e) ?_ ?_ ?_
    · intro e _
      apply (mem_listings _ _).mpr
      refine ⟨Subtype.val_injective.comp e.injective, ?_⟩
      ext i
      simp only [occupied,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩
        exact (e j).property
      · intro hi
        obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
        exact ⟨j,congrArg Subtype.val hj⟩
    · intro e _ d _ h
      exact Equiv.ext fun i => Subtype.ext (congrFun h i)
    · intro z hz
      obtain ⟨hi,hs⟩ := (mem_listings _ _).mp hz
      have h (i) : z i ∈ s := by rw [← hs]; exact Finset.mem_image_of_mem z (Finset.mem_univ i)
      let f := fun i => (⟨z i,h i⟩ : s)
      have hf : Bijective f := by
        refine ⟨fun i j he => hi (congrArg Subtype.val he),?_⟩
        intro i
        have hm : (i : Fin n) ∈ occupied z := by rw [hs]; exact i.property
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
        exact ⟨j,Subtype.ext hj⟩
      exact ⟨Equiv.ofBijective f hf,Finset.mem_univ _,rfl⟩
  · rename_i hk
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hi,hs⟩ := (mem_listings _ _).mp hz
    apply hk
    rw [← hs,occupied,Finset.card_image_of_injective _ hi, Finset.card_univ,Fintype.card_fin]

end Star
end Visibility
