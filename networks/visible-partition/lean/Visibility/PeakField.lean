module
public import Visibility.MinimalFace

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


def ClosedInsert (S : Set (Msg L)) :=
  ∀ ⦃u v⦄, u ∈ S → v ∈ S → attach M u v ∈ S

theorem ClosedInsert.preserves (hc : ClosedInsert M S) (hv : v ∈ S) :
    Preserves S (logField M v) := by
  intro u hu
  rw [turn_field]
  exact hc hu hv

theorem peak_field (hc : ClosedInsert M S) (hg : g ∈ directions M S E)
    (hi : Interior w) (hz : StableZero M S E w) :
    ∃ v j, E (logLink M v) = 0 ∧ (∀ i, g i ≤ g j) ∧
      ∀ u ∈ S, M.link v u = M.field j u := by
  obtain ⟨v,hv,hp,hc'⟩ := constant_peak M hg hi hz
  obtain ⟨j,hj⟩ := SBM.some_pos v
  refine ⟨v,j,StableZero.eval M hv,fun i => (hp hj).2 (hi i),?_⟩
  intro u hu
  have hs := hc.preserves M hu
  calc
    M.link v u = ∑ i, v.val i * M.field j u := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (v.property.1 i).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      have he := (hc' _ hs h hj).antisymm (hc' _ hs hj h)
      have he' := congrArg exp he
      simp only [logField,exp_log (M.field_pos _ _)] at he'
      rw [he']
    _ = M.field j u := by rw [← Finset.sum_mul,v.property.2,one_mul]

theorem mean_peak (hμ : μ.toMeasure.support ⊆ S) (i j : L)
    (he : ∀ u ∈ S, M.link v u = M.field j u) :
    weightedMean M μ i j = ∫ u, u.val i * logLink M v u ∂μ.toMeasure := by
  rw [weightedMean_eval]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with u hu
  change u.val i * log (M.field j u) = u.val i * log (M.link v u)
  rw [he u (hμ hu)]

theorem peak_zero (hc : ClosedInsert M S)
    (hμ : μ.toMeasure.support ⊆ S) (hν : ν.toMeasure.support ⊆ S)
    (i : L) (hg : g ∈ directions M S (weightedGap μ ν i))
    (hi : Interior w) (hz : StableZero M S (weightedGap μ ν i) w) :
    ∃ j, (∀ k, g k ≤ g j) ∧ weightedMean M ν i j - weightedMean M μ i j = 0 := by
  obtain ⟨v,j,hv,hj,he⟩ := peak_field M hc hg hi hz
  refine ⟨j,hj,?_⟩
  rw [mean_peak M hν i j he,mean_peak M hμ i j he]
  exact hv

end Leaf
end Visibility
