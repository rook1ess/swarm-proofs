module
public import Visibility.ChargeZero

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}


def term (w : Children L k) (u a : Msg L) (i : L) :=
  charge M w (vertex i) (vertex i) a +
    (row M w a i / value M w u a) • charge M w u (vertex i) a

def remainder (w : Children L k) (u a : Msg L) : C(Msg L,ℝ) :=
  (∑ i, u.val i • term M w u a i) - (2:ℝ) • charge M w u u a

theorem term_eval (w : Children L k) (u a v : Msg L) (i : L) :
    term M w u a i v = corner (row M w v) (row M w a) u i := by
  rw [corner,mix_row,mix_row]
  rfl

theorem remainder_eval (w : Children L k) (u a v : Msg L) :
    remainder M w u a v = error (row M w v) (row M w a) u := by
  rw [error_expansion (row_pos M w a),mix_row,quotient_row]
  simp only [remainder,ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,term_eval]
  rfl

theorem cancellation (hzero : ∀ i u, gap ν μ (charge M w u (vertex i) v) = 0)
    (u : Msg L) : gap ν μ (remainder M w u v) = -(2 * response M μ ν u v w) := by
  simp only [remainder,map_sub,map_sum,map_smul,term,map_add,hzero,mul_zero,add_zero,
    Finset.sum_const_zero,zero_sub,smul_eq_mul,response]

theorem path_cancellation {d b : ℝ} (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Ioo d b)
    (hm : M.HasPrior μ) (hn : M.HasPrior ν) (ho : Below d b μ ν)
    (hc : ∀ ⦃a z⦄, a ∈ S → z ∈ zeros M μ ν → attach M a z ∈ zeros M μ ν)
    (hmem : ∀ i, w i ∈ S) (hv : ∀ i, vertex i ∈ zeros M μ ν) (u a : Msg L) :
    gap ν μ (remainder M w u a) = -(2 * response M μ ν u a w) :=
  cancellation M (fun i z => charge_zero M hd hw hm hn ho hc hmem (hv i) z a) u

end Walk
end Visibility
