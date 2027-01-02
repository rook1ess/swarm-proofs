module
public import Visibility.ErrorExpansion

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}

variable {d b δ m ρ : ℝ} {x y : L → ℝ} {r : Msg L}


def row (w : Children L k) (v : Msg L) (i : L) := value M w (vertex i) v

theorem row_pos (w : Children L k) (v : Msg L) (i : L) : 0 < row M w v i := value_pos M _ _ _

theorem row_field (w : Children L k) (v : Msg L) (i : L) :
    row M w v i = weight M w v * M.field i (send M w v) := by
  rw [row,value,vertex_value]

theorem mix_row (w : Children L k) (v u : Msg L) :
    mix (row M w v) u = value M w u v := by
  simp only [mix,row_field,value,SBM.link,Finset.mul_sum,mul_left_comm (weight M w v)]

theorem jensen_row (w : Children L k) (r v a : Msg L) :
    jensen (row M w v) (row M w a) r = loss M w r v a := by
  rw [jensen,mix_row,mix_row]
  rfl

def odds (w : Children L k) (v a u : Msg L) := value M w u v / value M w u a

theorem quotient_row (w : Children L k) (v a u : Msg L) :
    quotient (row M w v) (row M w a) u = odds M w v a u := by
  rw [quotient,mix_row,mix_row,odds]

theorem odds_step (w : Children L k) (v a u z : Msg L) :
    odds M (prepend z w) v a u = odds M w v a (attach M z u) := by
  rw [odds,value_prepend,value_prepend,mul_div_mul_left _ _ (M.link_pos z u).ne']
  rfl

end Walk
end Visibility
