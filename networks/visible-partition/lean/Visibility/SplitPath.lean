module
public import Visibility.ReversePath

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


theorem chain_join (p : List (Msg L)) (z : Msg L) (q : Children L j) (u v : Msg L) :
    chain M (p ++ z :: List.ofFn q) u v =
      ∑ i, z.val i * chain M p u (vertex i) * value M q (vertex i) v := by
  induction p generalizing u with
  | nil =>
    rw [List.nil_append,chain,chain_value,← mix_row M q v (attach M z u),mix,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,attach_join M z u i,chain,M.link_comm u (vertex i),vertex_value,row]
  | cons a p ih =>
    rw [List.cons_append,chain,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [chain]
    ring

def join (p : Children L k) (z : Msg L) (q : Children L j) : Children L (k+(j+1)) :=
  Fin.append p (prepend z (flip q))

theorem value_join (p : Children L k) (z : Msg L) (q : Children L j) (u v : Msg L) :
    value M (join p z q) u v = ∑ i, z.val i * value M p u (vertex i) * value M q v (vertex i) := by
  rw [← chain_value,join,List.ofFn_fin_append,prepend,List.ofFn_cons,chain_join]
  simp only [chain_value,value_flip]

theorem join_integral (μ : Law L) {f : Children L (k+(j+1)) → ℝ} (hf : Continuous f) :
    (∫ w, f w ∂draws μ (k+(j+1))) =
    ∫ p, ∫ q, ∫ z, f (join p z q) ∂μ.toMeasure ∂draws μ j ∂draws μ k := by
  rw [append_integral μ hf]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  have hc : Continuous (fun w : Children L (j+1) => f (Fin.append p w)) :=
    hf.comp (append_cont.comp (continuous_const.prodMk continuous_id))
  dsimp only
  rw [draws_cons μ j hc]
  exact flip_integral μ (fun q : Children L j => ∫ z, f (Fin.append p (prepend z q)) ∂μ.toMeasure)

end Walk
end Visibility
