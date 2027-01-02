module
public import Visibility.Calibration

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Net
variable {n : ℕ} (g : Graph n)

open scoped Classical in
def passedSet (g : Graph n) := (Finset.range (horizon n + 1)).filter
  (fun i => (decode i).test n g)

def preferred (g : Graph n) (i : ℕ) :=
  i ∈ passedSet g ∧ ∀ l ∈ passedSet g, (decode l).claim ≤ (decode i).claim ∧
    ((decode l).claim = (decode i).claim → i ≤ l)

theorem first_best (h : (passedSet g).Nonempty) : ∃ i, preferred g i := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (passedSet g) (fun l => (decode l).claim) h
  let S := (passedSet g).filter (fun l => (decode l).claim = (decode i).claim)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S id hs
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
  refine ⟨k,h₁,fun l hl => ⟨(hmax l hl).trans_eq h₂.symm,fun he => ?_⟩⟩
  exact hmin l (Finset.mem_filter.mpr ⟨hl,he.trans h₂⟩)

/- Among the successful experiments use the largest count and then
the first index with that count. -/
open scoped Classical in
def pick (g : Graph n) :=
  if h : (passedSet g).Nonempty then Classical.choose (first_best g h) else 0

def estimate (n : ℕ) (g : Graph n) := (decode (pick g)).claim

def caught (j B : ℕ) (g : Graph n) :=
  pick g ≤ B ∧ estimate n g = j ∧ (decode (pick g)).test n g

theorem active_pick {i : ℕ} (hi : i ∈ passedSet g) : preferred g (pick g) := by
  have h : (passedSet g).Nonempty := ⟨i,hi⟩
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec (first_best g h)

theorem catch_of_test {E : Experiment} {j : ℕ} (hc : E.claim = j) (hi : code E ≤ horizon n)
    (hp : E.test n g) (hn : ¬ excess j n g) : caught j (code E) g := by
  classical
  have ha : code E ∈ passedSet g :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),by simpa⟩
  have h := active_pick g ha
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp h.1
  have hu : (decode (pick g)).claim ≤ j := le_of_not_gt
    (fun h' => hn ⟨⟨pick g,Finset.mem_range.mp hs⟩,h',ht⟩)
  have hh := h.2 _ ha
  rw [decode_code,hc] at hh
  have he := le_antisymm hu hh.1
  exact ⟨hh.2 he.symm,he,ht⟩

end Net

namespace SBM
open Net
variable {q j : ℕ} (M : SBM (Fin q))

theorem pick_tight (π : Grouping (Fin q) (Fin j)) (hl : M.Classes π (M.leftLaw 1).val) :
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (M.law n 1) (fun g => ¬ caught j B g) ≤ ε := by
  obtain ⟨E,hE,h⟩ := some_test M π hl
  refine ⟨code E,fun ε hε => ?_⟩
  filter_upwards [h _ (half_pos hε),(no_excess M π hl).eventually_lt_const (half_pos hε),
    horizon_large.eventually (eventually_ge_atTop (code E))] with n hn hu he
  rw [← prob_compl] at hn
  apply le_trans _ ((prob_union (M.law n 1) (fun g => ¬ E.test n g) (excess j n)).trans
    ((add_le_add hn hu.le).trans_eq (add_halves ε)))
  apply prob_mono
  intro g hg
  by_cases hp : E.test n g
  · exact Or.inr (Classical.byContradiction fun h' => hg (catch_of_test g hE he hp h'))
  · exact Or.inl hp

end SBM
end Visibility
