module
public import Visibility.WalkIteration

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


def risk (ζ μ : Law L) (r a : Msg L) (k : ℕ) :=
  ∫ w, penalty M μ r a w ∂draws ζ k

structure Comparison (t d b : ℝ) (μ ν χ ζ : Law L) (S : Set (Msg L)) : Prop where
  time : 0 < t
  lower : 0 < d
  box : ∀ i j, M.kernel i j ∈ Set.Ioo d b
  left : M.HasPrior μ
  right : M.HasPrior ν
  order : Below d b μ ν
  lhs : μ.toMeasure.support ⊆ S
  rhs : ν.toMeasure.support ⊆ S
  pure : ∀ i, vertex i ∈ zeros M μ ν
  region : S ⊆ zeros M μ ν
  exchange : Exchange M S (zeros M μ ν) χ ζ
  recursion : equation M t μ ν χ

variable (h : Comparison M t d b μ ν χ ζ S) (hr : r ∈ S) (hρ : 0 < ρ) (hi : ∀ i, ρ ≤ r.val i)

include h hr hρ hi

theorem averaged_response (k : ℕ) (u : Msg L) :
    |∫ w, response M μ ν u r w ∂draws χ k| ≤
    cubicConstant d b ρ * (1-d/b)^k * (risk M ζ ν r r k + risk M ζ μ r r k) := by
  rw [risk,risk,← penalty_transfer M h.exchange (h.region hr) hr h.pure h.rhs,
    ← penalty_transfer M h.exchange (h.region hr) hr h.pure h.lhs,
    ← integral_add (compact_int (penalty_cont M ν r r)) (compact_int (penalty_cont M μ r r)),
    ← integral_const_mul]
  apply integral_absolute (response_cont M μ ν u r)
    (continuous_const.mul ((penalty_cont M ν r r).add (penalty_cont M μ r r)))
  filter_upwards [children_ae χ k] with w hw
  apply response_bound M h.lower (fun i j => ⟨(h.box i j).1.le,(h.box i j).2.le⟩) hρ hi
  exact path_cancellation M h.lower h.box h.left h.right h.order h.exchange.reflect
    (fun i => h.exchange.source (hw i)) h.pure u r

theorem probe_bound (k : ℕ) (u : Msg L) :
    |probeGap M μ ν u| ≤
    cubicConstant d b ρ * (((1-d/b)*t)^k * risk M ζ ν r r k +
      ((1-d/b)*t)^k * risk M ζ μ r r k) := by
  rw [iterate M h.left h.right h.recursion k r,abs_mul,abs_of_pos (pow_pos h.time _)]
  apply (mul_le_mul_of_nonneg_left (averaged_response M h hr hρ hi k u)
    (pow_pos h.time k).le).trans_eq
  rw [mul_pow]
  ring

end Walk
end Visibility
