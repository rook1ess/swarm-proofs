module
public import Visibility.MarkedPattern

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Weighted
open Cycles DegreeTest
variable {n : ℕ} {U V : Finset (Fin n)} {s t : Finset (Edge n)}
    {L : Type*} [Fintype L] (M : SBM L) (w : ℕ → ℝ)

theorem disjoint_edges (hd : Disjoint U V) (hs : s ⊆ internal U) (ht : t ⊆ internal V) :
    Disjoint s t := Finset.disjoint_left.mpr fun _ h g =>
  Finset.disjoint_left.mp hd (internal_iff.mp (hs h)).1 (internal_iff.mp (ht g)).1

theorem ideal_on (hs : s ⊆ internal U) : OnCoords (ideal M w s U) U := by
  intro x y h
  rw [ideal,ideal]
  congr 1
  · apply Finset.prod_congr rfl
    intro e he
    have hv := internal_iff.mp (hs he)
    rw [Model.rate,Model.rate,h _ hv.1,h _ hv.2]
  exact Finset.prod_congr rfl fun i hi => by rw [h _ hi]

theorem nominal_union (hd : Disjoint U V) (hs : s ⊆ internal U) (ht : t ⊆ internal V) :
    nominal M w (s ∪ t) (U ∪ V) = nominal M w s U * nominal M w t V := by
  have : Nonempty L := M.inhabited
  unfold nominal Model.iid
  rw [← independent_functions (fun _ : Fin n => M.prior) U V hd (ideal_on M w hs)
    (ideal_on M w ht)]
  apply expect_congr
  intro x
  rw [ideal,ideal,ideal,Finset.prod_union hd,Finset.prod_union (disjoint_edges hd hs ht),
    mul_mul_mul_comm]

theorem internal_union (hs : s ⊆ internal U) (ht : t ⊆ internal V) :
    s ∪ t ⊆ internal (U ∪ V) :=
  Finset.union_subset (hs.trans (internal_mono Finset.subset_union_left))
    (ht.trans (internal_mono Finset.subset_union_right))

end Weighted
end Visibility
