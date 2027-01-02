module
public import Visibility.WalkContinuous

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}


structure Exchange (S Z : Set (Msg L)) (μ ν : Law L) : Prop where
  left : M.HasPrior μ
  right : M.HasPrior ν
  source : μ.toMeasure.support ⊆ S
  target : ν.toMeasure.support ⊆ S
  insert : ClosedInsert M S
  reflect : ∀ ⦃a u⦄, a ∈ S → u ∈ Z → attach M a u ∈ Z
  logs : ∀ ⦃u v⦄, u ∈ Z → v ∈ S → LogMatch μ ν (productField M u v)

theorem replace (h : Exchange M S Z μ ν) {f : Children L (k+1) → ℝ} (hf : Continuous f)
    (hh : ∀ w : Children L k, (∀ i, w i ∈ S) →
      (∫ a, f (prepend a w) ∂μ.toMeasure) = ∫ a, f (prepend a w) ∂ν.toMeasure)
    (hr : ∀ a ∈ S, (∫ w, f (prepend a w) ∂draws μ k) = ∫ w, f (prepend a w) ∂draws ν k) :
    (∫ w, f w ∂draws μ (k+1)) = ∫ w, f w ∂draws ν (k+1) := by
  rw [draws_cons μ k hf,draws_cons ν k hf]
  have hc : Continuous (Function.uncurry fun (w : Children L k) (a : Msg L) =>
      f (prepend a w)) := hf.comp (prepend_cont.comp (continuous_snd.prodMk continuous_fst))
  calc
    _ = ∫ w, ∫ a, f (prepend a w) ∂ν.toMeasure ∂draws μ k := by
      apply integral_congr_ae
      filter_upwards [children_ae μ k] with w hw
      exact hh w (fun i => h.source (hw i))
    _ = ∫ a, ∫ w, f (prepend a w) ∂draws μ k ∂ν.toMeasure :=
      integral_integral_swap (compact_int hc)
    _ = ∫ a, ∫ w, f (prepend a w) ∂draws ν k ∂ν.toMeasure := by
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ := ν.toMeasure)] with a ha
      exact hr a (h.target ha)
    _ = _ := (integral_integral_swap (compact_int hc)).symm

theorem Exchange.slot (h : Exchange M S Z μ ν) (hu : u ∈ Z) (hv : v ∈ S)
    (hw : ∀ i, w i ∈ S) {r : ℝ} (hr : 0 < r) :
    LogMatch μ ν ((r*weight M w v) • productField M u (send M w v)) := by
  have hl := h.logs hu (send_mem M h.insert hv hw)
  apply LogMatch.scale M h.left h.right hl _ (mul_pos hr (weight_pos M w v))
  intro a
  rw [product_mass]
  exact mul_pos (M.link_pos _ _) (M.link_pos _ _)

theorem value_linear (w : Children L k) (u v a : Msg L) (r : ℝ) :
    r * value M (prepend a w) u v =
      linearTest ((r*weight M w v) • productField M u (send M w v)) a := by
  rw [value_slot,← mul_assoc]
  simp only [linearTest,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

end Walk
end Visibility
