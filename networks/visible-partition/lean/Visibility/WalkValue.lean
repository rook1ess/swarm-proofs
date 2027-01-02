module
public import Visibility.SlotMatch
public import Visibility.SymmetricMarks

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}


def drop (w : Children L (k+1)) : Children L k := fun i => w i.succ

theorem drop_cont : Continuous (drop (L := L) (k := k)) :=
  continuous_pi fun i => continuous_apply i.succ

def send : {k : ℕ} → Children L k → Msg L → Msg L
  | 0, _, v => v
  | _+1, w, v => attach M (w 0) (send (drop w) v)

def weight : {k : ℕ} → Children L k → Msg L → ℝ
  | 0, _, _ => 1
  | _+1, w, v => weight (drop w) v * M.link (w 0) (send M (drop w) v)

def value (w : Children L k) (u v : Msg L) := weight M w v * M.link u (send M w v)

theorem weight_pos (w : Children L k) (v : Msg L) : 0 < weight M w v := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [weight]; exact mul_pos (ih _) (M.link_pos _ _)

theorem value_pos (w : Children L k) (u v : Msg L) : 0 < value M w u v :=
  mul_pos (weight_pos M w v) (M.link_pos _ _)

theorem send_prepend (a : Msg L) (w : Children L k) (v : Msg L) :
    send M (prepend a w) v = attach M a (send M w v) := by
  rw [send]
  rfl

theorem weight_prepend (a : Msg L) (w : Children L k) (v : Msg L) :
    weight M (prepend a w) v = weight M w v * M.link a (send M w v) := by
  rw [weight]
  rfl

theorem value_slot (a : Msg L) (w : Children L k) (u v : Msg L) :
    value M (prepend a w) u v =
    weight M w v * linearTest (productField M u (send M w v)) a := by
  rw [value,weight_prepend,send_prepend,product_mass,M.link_comm u,mul_assoc]

theorem value_prepend (a : Msg L) (w : Children L k) (u v : Msg L) :
    value M (prepend a w) u v =
    M.link a u * value M w (attach M a u) v := by
  have he : productField M u (send M w v) = productField M (send M w v) u :=
    funext fun i => mul_comm _ _
  rw [value_slot,he,product_mass,value,mul_left_comm]

end Walk
end Visibility
