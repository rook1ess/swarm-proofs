module
public import Visibility.OddsDecay

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}


def charge (w : Children L k) (u z a : Msg L) : C(Msg L,ℝ) :=
  ⟨fun v => value M w u v * log (value M w z v / value M w z a),
    (value_cont M continuous_const continuous_const continuous_id).mul
      (((value_cont M continuous_const continuous_const continuous_id).div_const _).log
        fun v => (div_pos (value_pos M w z v) (value_pos M w z a)).ne')⟩

theorem charge_cont (u z a : Msg L) :
    Continuous (fun w : Children L k => charge M w u z a) := by
  have hc : Continuous (fun p : Children L k × Msg L =>
      value M p.1 u p.2 * log (value M p.1 z p.2 / value M p.1 z a)) :=
    (value_cont M continuous_fst continuous_const continuous_snd).mul
      (((value_cont M continuous_fst continuous_const continuous_snd).div
        ((value_path M z a).comp continuous_fst) (fun p => (value_pos M p.1 z a).ne')).log
        fun p => (div_pos (value_pos M p.1 z p.2) (value_pos M p.1 z a)).ne')
  exact (⟨_,hc⟩ : C(Children L k × Msg L,ℝ)).curry.continuous

theorem charge_step (w : Children L k) (u z a y : Msg L) :
    charge M (prepend y w) u z a =
      M.link y u • charge M w (attach M y u) (attach M y z) a := by
  ext v
  simp only [charge,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,
    value_prepend,mul_div_mul_left _ _ (M.link_pos _ _).ne',mul_assoc]

theorem charge_empty (w : Children L 0) (u z a v : Msg L) :
    charge M w u z a v = M.link u v * log (M.link z v/M.link z a) := by
  simp only [charge,ContinuousMap.coe_mk,value,weight,send,one_mul]

def response (μ ν : Law L) (u a : Msg L) (w : Children L k) := gap ν μ (charge M w u u a)

theorem response_cont (μ ν : Law L) (u a : Msg L) :
    Continuous (response M μ ν u a (k := k)) :=
  (gap ν μ).continuous.comp (charge_cont M u u a)

theorem response_step (μ ν : Law L) (w : Children L k) (u a y : Msg L) :
    response M μ ν u a (prepend y w) = M.link y u * response M μ ν (attach M y u) a w := by
  rw [response,charge_step,map_smul]
  rfl

end Walk
end Visibility
