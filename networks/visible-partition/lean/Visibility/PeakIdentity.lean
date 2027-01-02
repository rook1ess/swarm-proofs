module
public import Visibility.PeakField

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


theorem peak_identity (hc : ClosedInsert M S)
    (hμ : μ.toMeasure.support ⊆ S) (hν : ν.toMeasure.support ⊆ S)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν) (i : L)
    (hi : Interior w) (hz : StableZero M S (weightedGap μ ν i) w) (j : L) :
    weightedMean M ν i j - weightedMean M μ i j = 0 := by
  let A := directions M S (weightedGap μ ν i)
  let a := weightedMean M ν i - weightedMean M μ i
  have h₁ := weightedGap_one M hm hn i
  have ha : a ∈ A := A.sub_mem (weightedMean_mem M h₁ hc hν i)
    (weightedMean_mem M h₁ hc hμ i)
  obtain ⟨k,hk,he⟩ := peak_zero M hc hμ hν i ha hi hz
  obtain ⟨l,hl,hf⟩ := peak_zero M hc hμ hν i (A.neg_mem ha) hi hz
  exact le_antisymm ((hk j).trans_eq he)
    ((show 0 = a l from hf.symm).le.trans (neg_le_neg_iff.mp (hl j)))

theorem vertex_value (j : L) (u : Msg L) : M.link (vertex j) u = M.field j u := by
  classical
  simp [SBM.link,vertex]

theorem peak_vertex (hc : ClosedInsert M S)
    (hμ : μ.toMeasure.support ⊆ S) (hν : ν.toMeasure.support ⊆ S)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν) (i : L)
    (hi : Interior w) (hz : StableZero M S (weightedGap μ ν i) w) (j : L) :
    weightedGap μ ν i (logLink M (vertex j)) = 0 := by
  have hh := peak_identity M hc hμ hν hm hn i hi hz j
  have he : ∀ u ∈ S, M.link (vertex j) u = M.field j u := fun u _ => vertex_value M j u
  rw [mean_peak M hν i j he,mean_peak M hμ i j he] at hh
  exact hh

end Leaf
end Visibility
