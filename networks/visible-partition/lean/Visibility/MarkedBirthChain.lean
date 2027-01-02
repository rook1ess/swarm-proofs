module
public import Visibility.ClockEstimate

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Side
open Pin Real Astra.Binary Grow SBM ReplicaMetric
variable {L Y Z : Type*} [Fintype L] [DecidableEq L] [Fintype Y] [Fintype Z]
  {n k : ℕ} [NeZero n] (W : Side L Y) (M : SBM L) {t b d ρ : ℝ}


def chargeStar (t : ℝ) (Q : FiniteLaw (Labels n L)) :=
  M.birthKL t Q + M.rootTest t (costTest W) Q

def isolate_root (N : Side (Labels (n+1) L) Z) :
    ((W.column (n+1)).append N).Iso
      ((W.tailColumn n).append (N.append (W.atLabel 0))) := by
  have h : ((W.atLabel 0).append (W.tailColumn n)).Iso (W.column (n+1)) :=
    split_tensor (fun i : Fin (n+1) => W.atLabel i)
  exact (h.symm.prod (Iso.refl N)).trans (((Iso.assoc _ _ _).trans
    (Iso.comm _ _)).trans (Iso.assoc _ _ _))

omit [NeZero n] [DecidableEq L] in
theorem tail_info (Q : FiniteLaw (Labels n L)) :
    (W.tailColumn n).info (M.extend Q) = (W.column n).info Q := by
  rw [info,Pin.price,tail_output]
  rfl

omit [NeZero n] [DecidableEq L] in
theorem tail_push (F : Eval (Labels (n+1) L)) (Q : FiniteLaw (Labels n L)) :
    condition (W.tailColumn n).kernel F (M.extend Q) =
      condition (W.column n).kernel (fun R => F (M.extend R)) Q := by
  simp only [condition,W.tail_output,W.tail_posterior]

omit [NeZero n] in
theorem star_mark_info (sm : Small (t/n) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    M.inspectTest (n := n) t (W.atLabel 0).info = M.rootTest t (costTest W) := by
  funext Q
  unfold inspectTest rootTest
  apply expect_congr
  intro y
  rw [at_info,SBM.vertex,M.after_root sm hu]
  rfl

theorem star_information (sm : Small (t/((n+1:ℕ):ℝ)) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) :
    let s := oldDensity n t
    ((M.network sm hu).append (W.atLabel 0)).info (M.extend Q) =
      M.rawD s Q + condition (M.channel s) (W.chargeStar M s) Q := by
  intro s
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs : Small (s/n) b := by unfold s;rw [old_rate hn];exact sm
  rw [append_info,← M.network_info hs hu]
  change M.graphCost t (M.extend Q) + condition (M.channel t) (W.atLabel 0).info
    (M.extend Q) = M.graphCost s Q + _
  rw [M.graph_chain hn sm hu,M.condition_split hn hs hu,W.star_mark_info M hs hu]
  simp only [chargeStar,condition,expect_add,add_assoc]
  rfl

theorem marked_chain (sm : Small (t/((n+1:ℕ):ℝ)) b) (hu : ∀ a i, M.kernel a i ≤ b)
    (Q : FiniteLaw (Labels n L)) :
    let s := oldDensity n t
    W.graphPrice M t (M.extend Q) = W.graphPrice M s Q +
      condition (W.column n).kernel (condition (M.channel s) (W.chargeStar M s)) Q := by
  intro s
  rw [graphPrice_eq W M sm hu,(W.isolate_root _).info_eq,append_info,W.tail_info,
    W.tail_push]
  simp only [s,W.star_information M sm hu,graphPrice,condition,expect_add,add_assoc]

theorem marked_increment (sm : Small (t/((n+1:ℕ):ℝ)) b) (hu : ∀ a i, M.kernel a i ≤ b) :
    let s := oldDensity n t
    W.graphPrice M t (M.iid (n+1)) = W.graphPrice M s (M.iid n) +
      W.fullEval M (n := n) s (W.chargeStar M s) := by
  rw [← M.extend_iid]
  exact W.marked_chain M sm hu _

end Side
end Visibility
