module
public import Visibility.ResponseBound

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b t ρ : ℝ} {r a : Msg L} {χ ζ : Law L}


open Ordered

def equation (t : ℝ) (μ ν χ : Law L) := ∀ u,
  probeGap M μ ν u = t * (∫ y, M.link y u * probeGap M μ ν (attach M y u) ∂χ.toMeasure)

theorem iterate (hm : M.HasPrior μ) (hn : M.HasPrior ν)
    (he : equation M t μ ν χ) (k : ℕ) (a u : Msg L) :
    probeGap M μ ν u = t^k * (∫ w, response M μ ν u a w ∂draws χ k) := by
  induction k generalizing u with
  | zero =>
    simp only [response_empty M hm hn,pow_zero,integral_const,probReal_univ,one_smul,one_mul]
  | succ k ih =>
    rw [draws_cons χ k (response_cont M μ ν u a)]
    have hc : Continuous (Function.uncurry fun (w : Children L k) (y : Msg L) =>
        response M μ ν u a (prepend y w)) :=
      (response_cont M μ ν u a).comp (prepend_cont.comp (continuous_snd.prodMk continuous_fst))
    change _ = t^(k+1) * (∫ w, ∫ y, response M μ ν u a (prepend y w)
      ∂χ.toMeasure ∂draws χ k)
    rw [integral_integral_swap (f := fun (w : Children L k) (y : Msg L) =>
      response M μ ν u a (prepend y w)) (compact_int hc)]
    rw [he u,pow_succ',mul_assoc,← integral_const_mul (t^k)]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp_rw [response_step]
    rw [integral_const_mul,ih,mul_left_comm]

theorem penalty_swap (χ μ : Law L) (r a : Msg L) (k : ℕ) :
    (∫ w, penalty M μ r a w ∂draws χ k) =
    ∫ v, ∫ w, loss M w r v a ∂draws χ k ∂μ.toMeasure := by
  have hc : Continuous (Function.uncurry fun (w : Children L k) (v : Msg L) =>
      loss M w r v a) := loss_cont M continuous_fst continuous_const continuous_snd continuous_const
  exact integral_integral_swap (compact_int hc)

theorem penalty_transfer (h : Exchange M S Z χ ζ) (hr : r ∈ Z) (ha : a ∈ S)
    (hj : ∀ i, vertex i ∈ Z) (hμ : μ.toMeasure.support ⊆ S) (k : ℕ) :
    (∫ w, penalty M μ r a w ∂draws χ k) = ∫ w, penalty M μ r a w ∂draws ζ k := by
  rw [penalty_swap,penalty_swap]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae (μ := μ.toMeasure)] with v hv
  exact same_loss M h k hr (hμ hv) ha hj

end Walk
end Visibility
