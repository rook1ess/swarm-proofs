module
public import Visibility.WalkValue

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Walk
open MeasureTheory Real ReplicaMetric Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {μ ν : Law L} {k : ℕ}
  {w : Children L k} {u v : Msg L} {S Z : Set (Msg L)}


theorem send_cont : Continuous (fun p : Children L k × Msg L => send M p.1 p.2) := by
  induction k with
  | zero => simp only [send];exact continuous_snd
  | succ k ih =>
    simp only [send]
    exact (attach_cont M).comp (((continuous_apply 0).comp continuous_fst).prodMk
      (ih.comp ((drop_cont.comp continuous_fst).prodMk continuous_snd)))

theorem weight_cont : Continuous (fun p : Children L k × Msg L => weight M p.1 p.2) := by
  induction k with
  | zero => simp only [weight];exact continuous_const
  | succ k ih =>
    simp only [weight]
    exact (ih.comp ((drop_cont.comp continuous_fst).prodMk continuous_snd)).mul
      (M.link_cont.comp (((continuous_apply 0).comp continuous_fst).prodMk
      ((send_cont M).comp ((drop_cont.comp continuous_fst).prodMk continuous_snd))))

theorem value_cont {X : Type*} [TopologicalSpace X] {a : X → Children L k} {f g : X → Msg L}
    (ha : Continuous a) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => value M (a x) (f x) (g x)) :=
  ((weight_cont M).comp (ha.prodMk hg)).mul
    (M.link_cont.comp (hf.prodMk ((send_cont M).comp (ha.prodMk hg))))

theorem value_path (u v : Msg L) : Continuous (fun w : Children L k => value M w u v) :=
  value_cont M continuous_id continuous_const continuous_const

theorem send_mem (hc : ClosedInsert M S) (hv : v ∈ S) (hw : ∀ i, w i ∈ S) :
    send M w v ∈ S := by
  induction k with
  | zero => simpa only [send]
  | succ k ih =>
    rw [send]
    exact hc (hw 0) (ih (fun i => hw i.succ))

end Walk
end Visibility
