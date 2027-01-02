module
public import Visibility.ShiftFace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Leaf
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {μ ν : Law L} {s z : ℝ} {k : ℕ}

open Ordered
variable (M : SBM L) {w v : Msg L} {S : Set (Msg L)} {g : L → ℝ}

variable {E : Dual L} {a : L → ℝ}


def active (w : Msg L) := Finset.univ.filter fun i => 0 < w.val i

theorem active_iff {i : L} : i ∈ active w ↔ 0 < w.val i := by simp [active]

theorem Peak.restrict {u : Msg L} (hw : Peak w g v) (hu : Peak v a u) : Peak w g u :=
  fun _ hi => hw (hu hi).1

theorem Peak.subset (hw : Peak w g v) : active v ⊆ active w :=
  fun _ hi => active_iff.mpr (hw (active_iff.mp hi)).1

theorem minimal_peak (hg : g ∈ directions M S E)
    (hi : Interior w) (hz : StableZero M S E w) :
    ∃ v, StableZero M S E v ∧ Peak w g v ∧
      ∀ u, StableZero M S E u → Peak w g u → (active v).card ≤ (active u).card := by
  classical
  obtain ⟨v,hv,hp⟩ := stable_peak M (turns_of_direction M hg hi hz)
  let p := fun n => ∃ v, StableZero M S E v ∧ Peak w g v ∧ (active v).card = n
  have h : ∃ n, p n := ⟨_,v,hv,hp,rfl⟩
  obtain ⟨a,ha,hpa,hc⟩ := Nat.find_spec h
  exact ⟨a,ha,hpa,fun u hu hpu => hc.le.trans (Nat.find_min' h ⟨u,hu,hpu,rfl⟩)⟩

theorem constant_peak (hg : g ∈ directions M S E)
    (hi : Interior w) (hz : StableZero M S E w) :
    ∃ v, StableZero M S E v ∧ Peak w g v ∧
      ∀ a, Preserves S a → ∀ ⦃i j⦄, 0 < v.val i → 0 < v.val j → a i ≤ a j := by
  obtain ⟨v,hv,hp,hmin⟩ := minimal_peak M hg hi hz
  refine ⟨v,hv,hp,?_⟩
  intro a ha i j hvi hvj
  obtain ⟨u,hu,hq⟩ := stable_peak M (g := a) (w := v)
    (fun n => StableZero.append M hv (ha.nat n))
  have he := Finset.eq_of_subset_of_card_le hq.subset (hmin u hu (hp.restrict hq))
  have huj : j ∈ active u := by rw [he];exact active_iff.mpr hvj
  exact (hq (active_iff.mp huj)).2 hvi

end Leaf
end Visibility
