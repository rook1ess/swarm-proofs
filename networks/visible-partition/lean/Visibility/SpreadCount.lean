module
public import Visibility.PackedMarks

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
variable {L C : Type*} [Fintype L] (M : SBM L) (π : Grouping L C)
    {k j : ℕ} [NeZero k] {d : ℝ} {h : Mark (Fin k)} {x : Labels k L}

theorem spread_pair (a c : L) (he : π.val a = π.val c) :
    |M.intensity h x a - M.intensity h x c| ≤ 2*M.markSpread π h x := by
  rw [two_mul]
  apply (abs_sub_le _ (M.intensity h x (point π (π.val a))) _).trans
  apply add_le_add (M.markSpread_bound π h x a)
  rw [abs_sub_comm,he]
  exact M.markSpread_bound π h x c

theorem inject_packed (hd : 0 < d) (hs : M.markSpread π h x ≤ d/8)
    {a : Fin j → L} (ha : ∀ i l, i ≠ l → d ≤ |M.intensity h x (a i) - M.intensity h x (a l)|) :
    Function.Injective (π.val ∘ a) := by
  intro i l he
  by_contra hn
  linarith [ha i l hn,M.spread_pair (h := h) (x := x) π (a i) (a l) he]

theorem count_packed [Fintype C] (hd : 0 < d) (hs : M.markSpread π h x ≤ d/8)
    (hp : M.Packed j d h x) : j ≤ Fintype.card C := by
  obtain ⟨a,ha⟩ := hp
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
    (M.inject_packed π hd hs ha)

/-- If exactly j classes are possible, j separated responses imply
simultaneous separation for every pair from different classes. -/
theorem all_packed (ρ : Grouping L (Fin j)) (hd : 0 < d) (hs : M.markSpread ρ h x ≤ d/8)
    (hp : M.Packed j d h x) : M.Separated ρ (d/2) h x := by
  obtain ⟨a,ha⟩ := hp
  have hi := M.inject_packed ρ hd hs ha
  have hu := Finite.surjective_of_injective hi
  rintro ⟨i,l⟩ hil
  obtain ⟨r,hr⟩ := hu (ρ.val i)
  obtain ⟨s,hs'⟩ := hu (ρ.val l)
  have hn : r ≠ s := by
    intro h
    subst s
    exact hil (hr.symm.trans hs')
  have h₁ := M.spread_pair (h := h) (x := x) ρ (a r) i hr
  have h₂ := M.spread_pair (h := h) (x := x) ρ (a s) l hs'
  change d/2 ≤ |M.intensity h x i - M.intensity h x l|
  have h₃ := abs_sub_le (M.intensity h x (a r)) (M.intensity h x i) (M.intensity h x (a s))
  have h₄ := abs_sub_le (M.intensity h x i) (M.intensity h x l) (M.intensity h x (a s))
  rw [abs_sub_comm (M.intensity h x l) (M.intensity h x (a s))] at h₄
  linarith [ha r s hn]

end SBM
end Visibility
