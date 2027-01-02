module
public import Visibility.EnergyJoin

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {j : ℕ} {t d b : ℝ}


abbrev PairSpace (L : Type*) [Fintype L] (k : ℕ) :=
  Children L k × Children L k × Msg L

def pairDraw (μ : Law L) (k : ℕ) := (draws μ k).prod ((draws μ k).prod μ.toMeasure)

instance pair_probability (μ : Law L) (k : ℕ) : IsProbabilityMeasure (pairDraw μ k) := by
  unfold pairDraw
  infer_instance

def paired (p : PairSpace L k) := join p.1 p.2.2 p.2.1

theorem paired_cont : Continuous (paired (L := L) (k := k)) := by
  have h : Continuous (flip (L := L) (k := k)) :=
    continuous_pi fun i => continuous_apply i.rev
  exact append_cont.comp (continuous_fst.prodMk
    (prepend_cont.comp ((continuous_snd.comp continuous_snd).prodMk
      (h.comp (continuous_fst.comp continuous_snd)))))

theorem pair_eval (μ : Law L) {f : PairSpace L k → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂pairDraw μ k) =
    ∫ p, ∫ q, ∫ z, f (p,q,z) ∂μ.toMeasure ∂draws μ k ∂draws μ k := by
  rw [pairDraw,integral_prod f (compact_int hf)]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  exact integral_prod (fun y => f (p,y)) (compact_int (hf.comp (continuous_const.prodMk continuous_id)))

theorem paired_eval (μ : Law L) {f : Children L (k+(k+1)) → ℝ} (hf : Continuous f) :
    (∫ x, f (paired x) ∂pairDraw μ k) = ∫ w, f w ∂draws μ (k+(k+1)) := by
  exact (pair_eval μ (f := fun x => f (paired x)) (hf.comp paired_cont)).trans
    (join_integral μ hf).symm

def part (i : L × L) (a : CrossIndex L) (x : PairSpace L k) :=
  contribution M x.1 x.2.2 x.2.1 i a

theorem part_cont (i : L × L) (a : CrossIndex L) : Continuous (part M i a (k := k)) :=
  ((covariance_cont M i a.1 a.2).comp continuous_fst).mul
    (((covariance_cont M i a.1 a.2).comp (continuous_fst.comp continuous_snd)).mul
      (((middle_cont a.1).mul (middle_cont a.2)).comp (continuous_snd.comp continuous_snd)))

end Walk
end Visibility
