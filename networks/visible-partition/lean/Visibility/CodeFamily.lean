module
public import Visibility.FamilyDecision
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace NoFinest
abbrev Digit := Fin 4 → Bool
abbrev Code := ℕ → Digit

theorem digit_card : Fintype.card Digit = 16 := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  norm_num

def cylinder (k : ℕ) (x : Code) : Set Code := {y | ∀ i, i < k → y i = x i}

theorem cylinder_self (k : ℕ) (x : Code) : x ∈ cylinder k x := fun _ _ => rfl

theorem cylinder_inside {U : Set Code} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ k x, cylinder k x ⊆ U := by
  obtain ⟨x,hx⟩ := hne
  by_contra h
  have h' (k) : ∃ y, y ∈ cylinder k x ∧ y ∉ U := by
    by_contra! hh
    exact h ⟨k,x,fun _ hy => hh _ hy⟩
  choose y hy hn using h'
  have he : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with k hk
    exact (hy k i hk).symm
  obtain ⟨k,hk⟩ := (he.eventually (hu.mem_nhds hx)).exists
  exact hn k hk

def subcode (k : ℕ) (x : Code) (d : Digit) := Function.update x k d

theorem sub_child {k : ℕ} {x y : Code} {d : Digit}
    (h : y ∈ cylinder (k+1) (subcode k x d)) :
    y ∈ cylinder k x ∧ y k = d := by
  constructor
  · intro i hi
    exact (h i (by omega)).trans (Function.update_of_ne (ne_of_lt hi) _ _)
  · exact (h k (by omega)).trans (Function.update_self _ _ _)

def diverge (x y : Code) (k : ℕ) := (∀ i, i < k → x i = y i) ∧ x k ≠ y k

theorem child_diff {k : ℕ} {x y u : Code} {d e : Digit} (hne : d ≠ e)
    (hx : x ∈ cylinder (k+1) (subcode k u d))
    (hy : y ∈ cylinder (k+1) (subcode k u e)) : diverge x y k := by
  have ha := sub_child hx
  have hb := sub_child hy
  exact ⟨fun i hi => (ha.1 i hi).trans (hb.1 i hi).symm,
    by rw [ha.2,hb.2]; exact hne⟩

end NoFinest
end Visibility
